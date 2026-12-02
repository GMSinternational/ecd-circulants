import EcdCirculants.Circulant
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Certificates for individual circulants

A *certificate* for `C_n(J)` lists, for every jump `j ∈ J`, the colour `c ∈ {0, …, 2k - 1}` of every
forward edge `{v, v + j}`, packed into a natural number with four bits per vertex.  The function
`checkAll` verifies the local condition of Proposition 2 at every vertex using only natural-number
arithmetic, so that `decide +kernel` can run it efficiently.  `ecdIndexEq_of_check` shows that a
successful check proves that the ecd index of `C_n(J)` is `|J| + 1`.
-/

namespace EcdCirculants

open SimpleGraph

namespace Cert

/-- The colour stored for vertex `v` in a packed row. -/
def cget (row v : ℕ) : ℕ := (row >>> (4 * v)) % 16

/-- The colours of the half-edges at `v`: forward and backward edge of each jump. -/
def colsAt (n v : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (j, row) :: t => cget row v :: cget row ((v + n - j) % n) :: colsAt n v t

/-- Insert the colours of a list into a bit mask, failing on a repeated colour or a colour that is
too large. -/
def foldIns (bound : ℕ) : List ℕ → ℕ → Option ℕ
  | [], m => some m
  | c :: t, m => if c < bound ∧ m.testBit c = false then foldIns bound t (m ||| (1 <<< c)) else none

/-- Colours `2i` and `2i + 1` are both present or both absent (for colours below `16`). -/
def paired (m : ℕ) : Bool := (m &&& 0x5555) == ((m >>> 1) &&& 0x5555)

/-- The local check at one vertex. -/
def checkV (n bound : ℕ) (JR : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  match foldIns bound (colsAt n v JR) 0 with
  | none => false
  | some m => paired m

/-- The local check at the vertices `0, …, k - 1`. -/
def checkAll (n bound : ℕ) (JR : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | k + 1 => checkV n bound JR k && checkAll n bound JR k

lemma checkAll_spec {n bound : ℕ} {JR : List (ℕ × ℕ)} {k : ℕ} (h : checkAll n bound JR k = true)
    {v : ℕ} (hv : v < k) : checkV n bound JR v = true := by
  induction k with
  | zero => exact absurd hv (Nat.not_lt_zero _)
  | succ k ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · exact ih h.2 hv
    · exact h.1

lemma testBit_or_shift (m c k : ℕ) :
    (m ||| (1 <<< c)).testBit k = (m.testBit k || decide (k = c)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : k = c
  · subst h; simp
  · simp [h, Ne.symm h]

lemma foldIns_spec {bound : ℕ} :
    ∀ (L : List ℕ) (m M : ℕ), foldIns bound L m = some M →
      (∀ c ∈ L, c < bound) ∧ L.Nodup ∧ (∀ c ∈ L, m.testBit c = false) ∧
        (∀ k, M.testBit k = (m.testBit k || decide (k ∈ L)))
  | [], m, M, h => by
    simp only [foldIns, Option.some.injEq] at h
    subst h
    simp
  | c :: t, m, M, h => by
    simp only [foldIns] at h
    split_ifs at h with hc
    obtain ⟨h1, h2, h3, h4⟩ := foldIns_spec t _ M h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc.1
      · exact h1 d hd
    · refine List.nodup_cons.mpr ⟨fun hct => ?_, h2⟩
      have := h3 c hct
      rw [testBit_or_shift] at this
      simp at this
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc.2
      · have := h3 d hd
        rw [testBit_or_shift] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1
    · intro k
      rw [h4 k, testBit_or_shift]
      simp only [List.mem_cons]
      by_cases hk : k = c <;> simp [hk, or_comm]

lemma paired_spec {m : ℕ} (h : paired m = true) {c : ℕ} (hc : c < 16) :
    m.testBit c = m.testBit (if c % 2 = 0 then c + 1 else c - 1) := by
  have heq : m &&& 0x5555 = (m >>> 1) &&& 0x5555 := by simpa [paired] using h
  have key : ∀ i < 8, m.testBit (2 * i) = m.testBit (2 * i + 1) := by
    intro i hi
    have := congrArg (fun x => x.testBit (2 * i)) heq
    simp only [Nat.testBit_land, Nat.testBit_shiftRight] at this
    have hK : (0x5555 : ℕ).testBit (2 * i) = true := by interval_cases i <;> decide
    rw [hK, Bool.and_true, Bool.and_true] at this
    rw [this, show 1 + 2 * i = 2 * i + 1 by ring]
  split_ifs with hp
  · obtain ⟨i, rfl⟩ : ∃ i, c = 2 * i := ⟨c / 2, by lia⟩
    exact key i (by lia)
  · obtain ⟨i, rfl⟩ : ∃ i, c = 2 * i + 1 := ⟨c / 2, by lia⟩
    rw [show 2 * i + 1 - 1 = 2 * i by lia]
    exact (key i (by lia)).symm

/-- The partner colour. -/
def partner (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c - 1

/-- Consequences of a successful local check at a vertex. -/
lemma checkV_spec {n bound v : ℕ} {JR : List (ℕ × ℕ)} (hb : bound ≤ 16)
    (h : checkV n bound JR v = true) :
    (∀ c ∈ colsAt n v JR, c < bound ∧ partner c ∈ colsAt n v JR) ∧ (colsAt n v JR).Nodup := by
  unfold checkV at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i M hM
    obtain ⟨h1, h2, -, h4⟩ := foldIns_spec _ 0 M hM
    refine ⟨fun c hc => ⟨h1 c hc, ?_⟩, h2⟩
    have hcb := h1 c hc
    have hMc : M.testBit c = true := by rw [h4]; simp [hc]
    have := paired_spec h (by lia : c < 16)
    rw [hMc] at this
    have hp := this.symm
    rw [h4] at hp
    simpa [partner] using hp

/-- The row of a jump in a certificate. -/
def rowOf (JR : List (ℕ × ℕ)) (j : ℕ) : ℕ := (JR.lookup j).getD 0

lemma mem_colsAt {n v : ℕ} {JR : List (ℕ × ℕ)} {c : ℕ} :
    c ∈ colsAt n v JR ↔ ∃ p ∈ JR, c = cget p.2 v ∨ c = cget p.2 ((v + n - p.1) % n) := by
  induction JR with
  | nil => simp [colsAt]
  | cons p t ih =>
    obtain ⟨j, row⟩ := p
    simp only [colsAt, List.mem_cons, ih, exists_eq_or_imp]
    rw [or_assoc]

lemma lookup_eq_of_mem {JR : List (ℕ × ℕ)} (hnd : (JR.map Prod.fst).Nodup) {j row : ℕ}
    (h : (j, row) ∈ JR) : JR.lookup j = some row := by
  induction JR with
  | nil => simp at h
  | cons p t ih =>
    obtain ⟨j', row'⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h with h1 | h2
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp [List.lookup]
    · have hne : j ≠ j' := by
        rintro rfl
        exact hnd.1 ⟨(j, row), h2, rfl⟩
      have hb : (j == j') = false := by simpa using hne
      simp only [List.lookup, hb]
      exact ih hnd.2 h2

lemma colsAt_eq_flatMap {n v : ℕ} {JR : List (ℕ × ℕ)} :
    colsAt n v JR = JR.flatMap (fun p => [cget p.2 v, cget p.2 ((v + n - p.1) % n)]) := by
  induction JR with
  | nil => rfl
  | cons p t ih => obtain ⟨j, row⟩ := p; simp [colsAt, ih]

end Cert

open Cert in
/-- **Certificate soundness.** If the check succeeds, the ecd index of `C_n(J)` is `|J| + 1`,
where `J` is the list of first components of `JR`. -/
theorem ecdIndexEq_of_check {n : ℕ} [NeZero n] (JR : List (ℕ × ℕ))
    (hJ : GoodJumps n (JR.map Prod.fst).toFinset) (hnd : (JR.map Prod.fst).Nodup)
    (hne : JR ≠ []) (hb : 2 * (JR.length + 1) ≤ 16)
    (hcheck : checkAll n (2 * (JR.length + 1)) JR n = true) :
    EcdIndexEq (C n (JR.map Prod.fst).toFinset) (JR.length + 1) := by
  classical
  set J := (JR.map Prod.fst).toFinset with hJdef
  have hcard : J.card = JR.length := by
    rw [hJdef, List.toFinset_card_of_nodup hnd, List.length_map]
  suffices H : EcdIndexEq (C n J) (J.card + 1) by rwa [hcard] at H
  set K := J.card + 1 with hK
  have hKpos : 0 < K := by lia
  let col : ℕ → Fin K × Bool := fun c => (⟨c / 2 % K, Nat.mod_lt _ hKpos⟩, decide (c % 2 = 1))
  let g : ℕ → ZMod n → Fin K × Bool := fun j v => col (cget (rowOf JR j) v.val)
  -- the colour of a half-edge
  let hc : ZMod n → HalfEdge J → ℕ := fun v h =>
    if h.2 then cget (rowOf JR h.1) v.val else cget (rowOf JR h.1) ((v.val + n - h.1) % n)
  have hjn : ∀ j ∈ J, j ≤ n := fun j hj => by have := hJ.lt j hj; lia
  have hcol : ∀ v (h : HalfEdge J), hcol g v h = col (hc v h) := by
    rintro v ⟨⟨j, hj⟩, σ⟩
    cases σ
    · simp only [hcol, g, hc, Bool.false_eq_true, ↓reduceIte]
      rw [val_sub_natCast v (hjn j hj), show v.val + (n - j) = v.val + n - j by
        have := hjn j hj; lia]
    · rfl
  have hrow : ∀ p ∈ JR, rowOf JR p.1 = p.2 := by
    intro p hp
    simp [rowOf, lookup_eq_of_mem hnd (show (p.1, p.2) ∈ JR from hp)]
  have hfst : ∀ p ∈ JR, p.1 ∈ J := by
    intro p hp; rw [hJdef, List.mem_toFinset]; exact List.mem_map_of_mem hp
  have hmemJR : ∀ j ∈ J, (j, rowOf JR j) ∈ JR := by
    intro j hj
    rw [hJdef, List.mem_toFinset, List.mem_map] at hj
    obtain ⟨p, hmem, rfl⟩ := hj
    rw [hrow p hmem]; exact hmem
  -- the local list at `v`
  have hloc : ∀ v : ZMod n,
      (∀ c ∈ colsAt n v.val JR, c < 2 * K ∧ partner c ∈ colsAt n v.val JR) ∧
        (colsAt n v.val JR).Nodup := by
    intro v
    have := checkV_spec (n := n) (v := v.val) (JR := JR) hb
      (checkAll_spec hcheck (ZMod.val_lt v))
    have hKl : K = JR.length + 1 := by rw [hK, hcard]
    rw [hKl]; exact this
  have hin : ∀ v (h : HalfEdge J), hc v h ∈ colsAt n v.val JR := by
    rintro v ⟨⟨j, hj⟩, σ⟩
    rw [mem_colsAt]
    refine ⟨(j, rowOf JR j), hmemJR j hj, ?_⟩
    cases σ <;> simp [hc]
  have hsurj : ∀ v, ∀ c ∈ colsAt n v.val JR, ∃ h : HalfEdge J, hc v h = c := by
    intro v c hcm
    rw [mem_colsAt] at hcm
    obtain ⟨p, hp, h1 | h1⟩ := hcm
    · exact ⟨(⟨p.1, hfst p hp⟩, true), by simp [hc, hrow p hp, h1]⟩
    · exact ⟨(⟨p.1, hfst p hp⟩, false), by simp [hc, hrow p hp, h1]⟩
  have hinj : ∀ v (h h' : HalfEdge J), h ≠ h' → hc v h ≠ hc v h' := by
    intro v h h' hne heq
    have hnd' := (hloc v).2
    rw [colsAt_eq_flatMap, List.nodup_flatMap] at hnd'
    obtain ⟨hsub, hpw⟩ := hnd'
    obtain ⟨⟨j, hj⟩, σ⟩ := h
    obtain ⟨⟨j', hj'⟩, σ'⟩ := h'
    by_cases hjj : j = j'
    · subst hjj
      have hσ : σ ≠ σ' := fun h => hne (by rw [h])
      have := hsub _ (hmemJR j hj)
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, and_true] at this
      cases σ <;> cases σ' <;> simp_all [hc]
    · have hsymm : Std.Symm (Function.onFun List.Disjoint
          (fun p : ℕ × ℕ => [cget p.2 v.val, cget p.2 ((v.val + n - p.1) % n)])) :=
        ⟨fun a b h => List.Disjoint.symm h⟩
      have hd := hpw.forall (hmemJR j hj) (hmemJR j' hj')
        (by intro h; exact hjj (congrArg Prod.fst h))
      rw [Function.onFun, List.disjoint_left] at hd
      apply hd (a := hc v (⟨j, hj⟩, σ))
      · cases σ <;> simp [hc]
      · rw [heq]; cases σ' <;> simp [hc]
  have hclass : ∀ c c' : ℕ, c < 2 * K → c' < 2 * K →
      ((col c).1 = (col c').1 ↔ c / 2 = c' / 2) := by
    intro c c' hc1 hc2
    simp only [col, Fin.mk.injEq]
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ecdIndexEq_of_local hJ ?_ g ?_ ?_
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil JR hne
    exact ⟨p.1, hfst p hp⟩
  · intro v h
    have hm := hin v h
    obtain ⟨hlt, hpm⟩ := (hloc v).1 _ hm
    obtain ⟨h', hh'⟩ := hsurj v _ hpm
    have hplt := ((hloc v).1 _ hpm).1
    refine ⟨h', ?_, ?_⟩
    · intro heq; subst heq
      unfold partner at hh'; split_ifs at hh' <;> lia
    · rw [hcol, hcol, hclass _ _ (by rw [hh']; exact hplt) hlt, hh']
      unfold partner; split_ifs <;> lia
  · intro v h h' hne hcl
    rw [hcol, hcol] at hcl ⊢
    have h1 := ((hloc v).1 _ (hin v h)).1
    have h2 := ((hloc v).1 _ (hin v h')).1
    rw [hclass _ _ h1 h2] at hcl
    have := hinj v h h' hne
    simp only [col, ne_eq, decide_eq_decide]
    lia


namespace Cert

/-- All side conditions of a certificate, as one Boolean check. -/
def certOK (n : ℕ) (J rows : List ℕ) : Bool :=
  n % 2 == 1 && J.Nodup && !J.isEmpty && J.all (fun j => 0 < j && 2 * j < n) &&
    2 * (J.length + 1) ≤ 16 && J.length == rows.length &&
    checkAll n (2 * (J.zip rows).length + 2) (J.zip rows) n

end Cert

open Cert in
/-- A certificate that passes `certOK` proves that `C_n(J)` has ecd index `|J| + 1`. -/
theorem ecdIndexEq_of_certOK (n : ℕ) (J rows : List ℕ) (h : certOK n J rows = true) :
    EcdIndexEq (C n J.toFinset) (J.length + 1) := by
  simp only [certOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hodd, hnd⟩, hne⟩, hj⟩, hb⟩, hlen⟩, hc⟩ := h
  have hn : NeZero n := ⟨by lia⟩
  have hzip : (J.zip rows).map Prod.fst = J := List.map_fst_zip (by lia)
  have hzl : (J.zip rows).length = J.length := by simp [List.length_zip, hlen]
  have hJ : GoodJumps n ((J.zip rows).map Prod.fst).toFinset := by
    rw [hzip]
    refine ⟨Nat.odd_iff.mpr hodd, fun j hj' => ?_, fun j hj' => ?_⟩
    · exact (hj j (List.mem_toFinset.mp hj')).1
    · exact (hj j (List.mem_toFinset.mp hj')).2
  have := ecdIndexEq_of_check (J.zip rows) hJ (by rw [hzip]; exact hnd)
    (by intro h; rw [h] at hzl; simp at hzl; exact hne (List.length_eq_zero_iff.mp hzl.symm))
    (by rw [hzl]; exact hb) (by rw [hzl]; convert hc using 2; rw [hzl]; ring)
  rwa [hzip, hzl] at this

end EcdCirculants
