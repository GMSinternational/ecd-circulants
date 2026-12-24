import EcdCirculants.BlockCert
import EcdCirculants.BlockTransport
import Mathlib.Data.Finset.Sort

/-!
# All sets of four jumps from representatives under multiplication by units

`exists_quad_of_certs`: if a list of certificates passes `quadOk`, and `quadCover` finds, for every
connected set `{a, b, c, d}` of jumps of `C_m`, a unit that maps it to the jumps of a certificate,
then every such set has a colouring whose last class is one 4-cycle.  Sets of jumps are compared
as bit masks.
-/

namespace EcdCirculants

open Cert

/-- The bit mask of a list. -/
def mask : List ℕ → ℕ
  | [] => 0
  | l :: t => mask t ||| (1 <<< l)

lemma testBit_mask (k : ℕ) : ∀ L : List ℕ, (mask L).testBit k = decide (k ∈ L)
  | [] => by simp [mask]
  | l :: t => by
    rw [mask, testBit_or_shift, testBit_mask k t]
    simp only [List.mem_cons, Bool.decide_or, Bool.or_comm]

/-- The check of one certificate `(a, b, JR)`; the last class is the 4-cycle `0, a, a + b, b`. -/
def quadOk (m : ℕ) (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  blockCheck m 4 [0, e.1, e.1 + e.2.1, e.2.1] e.2.2 && decide ((e.2.2.map Prod.fst).Nodup) &&
    e.2.2.all fun p => decide (p.1 ≤ m)

/-- Every connected set `{a, b, c, d}` of jumps at most `k` has a unit multiple with a mask in
`B`. -/
def quadCover (m k B : ℕ) : Bool :=
  (List.range (k + 1)).all fun a => decide (a = 0) || (List.range (k + 1)).all fun b =>
    decide (b ≤ a) || (List.range (k + 1)).all fun c => decide (c ≤ b) ||
      (List.range (k + 1)).all fun d => decide (d ≤ c) ||
        decide (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd m a) b) c) d ≠ 1) ||
          (List.range m).any fun u => decide (Nat.gcd u m = 1) &&
            B.testBit (mask [nf m (u * a), nf m (u * b), nf m (u * c), nf m (u * d)])

/-- **Representatives suffice.** -/
theorem exists_quad_of_certs {m k : ℕ} [NeZero m] (hk : m = 2 * k + 1)
    (E : List (ℕ × ℕ × List (ℕ × ℕ))) (hE : E.all (quadOk m) = true)
    (hcov : quadCover m k (mask (E.map fun e => mask (e.2.2.map Prod.fst))) = true)
    {L : Finset ℕ} (hL : L.card = 4) (hr : ∀ l ∈ L, 0 < l ∧ 2 * l < m)
    (hcon : ∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1) :
    ∃ S : Finset (ZMod m), S.card ≤ 4 ∧ Nonempty (BlockColouring m L 4 S) := by
  classical
  let e := L.orderEmbOfFin hL
  have hmem : ∀ i, e i ∈ L := fun i => L.orderEmbOfFin_mem hL i
  have hsurj : ∀ l ∈ L, l = e 0 ∨ l = e 1 ∨ l = e 2 ∨ l = e 3 := fun l hl => by
    have : l ∈ Set.range e := by rw [Finset.range_orderEmbOfFin L hL]; exact hl
    obtain ⟨i, rfl⟩ := this
    fin_cases i <;> simp
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have hle : ∀ i, e i ∈ List.range (k + 1) := fun i =>
    List.mem_range.mpr (by have := hr _ (hmem i); lia)
  have hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd m (e 0)) (e 1)) (e 2)) (e 3) = 1 := by
    have d1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd m (e 0)) (e 1)) (e 2)) (e 3)
    have d2 := d1.trans (Nat.gcd_dvd_left _ _)
    have d3 := d2.trans (Nat.gcd_dvd_left _ _)
    refine hcon _ (d3.trans (Nat.gcd_dvd_left _ _)) fun l hl => ?_
    rcases hsurj l hl with rfl | rfl | rfl | rfl
    exacts [d3.trans (Nat.gcd_dvd_right _ _), d2.trans (Nat.gcd_dvd_right _ _),
      d1.trans (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_right _ _]
  simp only [quadCover, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
  have c1 := (hcov _ (hle 0)).resolve_left (hr _ (hmem 0)).1.ne'
  have c2 := (c1 _ (hle 1)).resolve_left h01.not_ge
  have c3 := (c2 _ (hle 2)).resolve_left h12.not_ge
  have c4 := (c3 _ (hle 3)).resolve_left (fun h => h.elim h23.not_ge (fun h => h hg))
  obtain ⟨u, -, hu⟩ := List.any_eq_true.mp c4
  rw [Bool.and_eq_true, decide_eq_true_eq, testBit_mask, decide_eq_true_eq] at hu
  obtain ⟨hu, hB⟩ := hu
  obtain ⟨x, hx, hxm⟩ := List.mem_map.mp hB
  have hx' := List.all_eq_true.mp hE x hx
  simp only [quadOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx'
  let F := BlockColouring.ofCheck (by norm_num) hx'.1.2 hx'.2 hx'.1.1
  obtain ⟨S, hS, hF⟩ := F.exists_scale (J' := L) hu hr (fun j => by
    have h1 := congrArg (fun y => y.testBit j) hxm
    simp only [testBit_mask, decide_eq_decide] at h1
    rw [List.mem_toFinset, h1]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h)
      exacts [⟨_, hmem 0, h.symm⟩, ⟨_, hmem 1, h.symm⟩, ⟨_, hmem 2, h.symm⟩, ⟨_, hmem 3, h.symm⟩]
    · rintro ⟨l, hl, h⟩
      rcases hsurj l hl with rfl | rfl | rfl | rfl
      exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
        Or.inr (Or.inr (Or.inr h.symm))])
  exact ⟨S, hS.trans ((List.toFinset_card_le _).trans (by simp)), hF⟩

end EcdCirculants
