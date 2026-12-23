import EcdCirculants.Cert
import EcdCirculants.SquarePair

/-!
# Colourings with five classes that repeat along columns

Let `n = q m` with `q ≥ 5` odd, and let the jumps be `q x₀, q x₁, q x₂` and `a` with
`gcd(a, q) = 1`.  Every vertex is `c a + y q` with `0 ≤ c < q` (column) and `y ∈ ℤ_m` (row).  A
table gives the colour of each forward edge from the row and the type of the column: first, last,
odd or even in between.  All edges of the jump `a` from the last column have colour `0`, so the
shift of the rows between the last and the first column does not matter.  If finitely many local
checks succeed (`colCheck`), the ecd index of `C_n` is 5 (`ecdIndexEq_of_columnTable`).
-/

namespace EcdCirculants

open Cert

/-- The colours `L` at a vertex are distinct, below `10`, and closed under `2 i ↔ 2 i + 1`. -/
def locCheck (L : List ℕ) : Bool :=
  match foldIns 10 L 0 with
  | none => false
  | some M => paired M

lemma locCheck_spec {L : List ℕ} (h : locCheck L = true) :
    (∀ c ∈ L, c < 10 ∧ partner c ∈ L) ∧ L.Nodup := by
  unfold locCheck at h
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

/-- The colours at `v`, given the forward colours `g i` of four jumps `jj i`. -/
def vlist {n : ℕ} (jj : Fin 4 → ℕ) (g : Fin 4 → ZMod n → ℕ) (v : ZMod n) : List ℕ :=
  [g 0 v, g 0 (v - (jj 0 : ℕ)), g 1 v, g 1 (v - (jj 1 : ℕ)),
   g 2 v, g 2 (v - (jj 2 : ℕ)), g 3 v, g 3 (v - (jj 3 : ℕ))]

/-- Four jumps with forward colours in `0, …, 9` that pass the local check at every vertex. -/
theorem ecdIndexEq_of_digits {n : ℕ} [NeZero n] (jj : Fin 4 → ℕ) (hinj : Function.Injective jj)
    (hJ : GoodJumps n (Finset.univ.image jj)) (g : Fin 4 → ZMod n → ℕ)
    (hloc : ∀ v, locCheck (vlist jj g v) = true) :
    EcdIndexEq (C n (Finset.univ.image jj)) 5 := by
  classical
  set J := Finset.univ.image jj with hJdef
  have hcard : J.card = 4 := by
    rw [hJdef, Finset.card_image_of_injective _ hinj]; rfl
  suffices H : EcdIndexEq (C n J) (J.card + 1) by rwa [hcard] at H
  have hK : J.card + 1 = 5 := by rw [hcard]
  let col : ℕ → Fin (J.card + 1) × Bool := fun c =>
    (⟨c / 2 % (J.card + 1), Nat.mod_lt _ (by lia)⟩, decide (c % 2 = 1))
  let ix : ℕ → Fin 4 := fun j => if h : ∃ i, jj i = j then h.choose else 0
  have hix : ∀ i, ix (jj i) = i := fun i => by
    have h : ∃ i', jj i' = jj i := ⟨i, rfl⟩
    simp only [ix, dif_pos h]; exact hinj h.choose_spec
  let H : ZMod n → Fin 4 × Bool → ℕ := fun v p => if p.2 then g p.1 v else g p.1 (v - (jj p.1 : ℕ))
  have hmem : ∀ v p, H v p ∈ vlist jj g v := by
    rintro v ⟨i, σ⟩; fin_cases i <;> cases σ <;> simp [H, vlist]
  have hsurj : ∀ v, ∀ c ∈ vlist jj g v, ∃ p, H v p = c := by
    intro v c hc
    simp only [vlist, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨(0, true), rfl⟩, ⟨(0, false), rfl⟩, ⟨(1, true), rfl⟩, ⟨(1, false), rfl⟩,
      ⟨(2, true), rfl⟩, ⟨(2, false), rfl⟩, ⟨(3, true), rfl⟩, ⟨(3, false), rfl⟩]
  have hHinj : ∀ v, Function.Injective (H v) := by
    intro v
    have hnd := (locCheck_spec (hloc v)).2
    let pos : Fin 4 × Bool → Fin (vlist jj g v).length := fun p =>
      ⟨2 * p.1.val + (if p.2 then 0 else 1), by
        have := p.1.isLt
        change _ < 8
        split_ifs <;> lia⟩
    have hpos : ∀ p, (vlist jj g v).get (pos p) = H v p := by
      rintro ⟨i, σ⟩; fin_cases i <;> cases σ <;> rfl
    intro p p' h
    rw [← hpos, ← hpos] at h
    have h1 := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h)
    simp only [pos] at h1
    obtain ⟨i, σ⟩ := p
    obtain ⟨i', σ'⟩ := p'
    cases σ <;> cases σ' <;> simp at h1 ⊢ <;> lia
  have hhc : ∀ v (h : HalfEdge J), hcol (fun j v => col (g (ix j) v)) v h = col (H v (ix h.1, h.2)) := by
    rintro v ⟨⟨j, hj⟩, σ⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    cases σ <;> simp [hcol, H, hix]
  have hclass : ∀ c c' : ℕ, c < 10 → c' < 10 → ((col c).1 = (col c').1 ↔ c / 2 = c' / 2) := by
    intro c c' h1 h2
    simp only [col, Fin.mk.injEq]
    rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
  have hixinj : ∀ h h' : HalfEdge J, (ix h.1, h.2) = (ix h'.1, h'.2) → h = h' := by
    rintro ⟨⟨j, hj⟩, σ⟩ ⟨⟨j', hj'⟩, σ'⟩ he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hj'
    simp only [hix, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he; rfl
  refine ecdIndexEq_of_local hJ (Finset.card_pos.mp (by lia)) (fun j v => col (g (ix j) v)) ?_ ?_
  · intro v h
    obtain ⟨hlt, hp⟩ := (locCheck_spec (hloc v)).1 _ (hmem v (ix h.1, h.2))
    obtain ⟨⟨i, σ⟩, hiσ⟩ := hsurj v _ hp
    have hplt := ((locCheck_spec (hloc v)).1 _ hp).1
    refine ⟨(⟨jj i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, σ), ?_, ?_⟩
    · intro he
      rw [← he] at hiσ
      simp only [hix] at hiσ
      unfold partner at hiσ; split_ifs at hiσ <;> lia
    · rw [hhc, hhc]
      simp only [hix]
      rw [hiσ, hclass _ _ hplt hlt]
      unfold partner; split_ifs <;> lia
  · intro v h h' hne hcl
    rw [hhc, hhc] at hcl ⊢
    have h1 := ((locCheck_spec (hloc v)).1 _ (hmem v (ix h.1, h.2))).1
    have h2 := ((locCheck_spec (hloc v)).1 _ (hmem v (ix h'.1, h'.2))).1
    rw [hclass _ _ h1 h2] at hcl
    have := (hHinj v).ne (fun he => hne (hixinj h h' he))
    simp only [col, ne_eq, decide_eq_decide]
    lia

/-- Entry of a column table: column type `κ`, row `y`, jump `i`. -/
def tget (T : List ℕ) (κ y i : ℕ) : ℕ := cget (T.getD κ 0) (4 * y + i)

/-- The colours at row `y` of a column of type `κ` whose previous column has type `p`. -/
def tlist (m x₀ x₁ x₂ : ℕ) (T : List ℕ) (κ p y : ℕ) : List ℕ :=
  [tget T κ y 0, tget T κ ((y + (m - x₀)) % m) 0, tget T κ y 1, tget T κ ((y + (m - x₁)) % m) 1,
   tget T κ y 2, tget T κ ((y + (m - x₂)) % m) 2, tget T κ y 3, tget T p y 3]

/-- All local checks of a column table. -/
def colCheck (m x₀ x₁ x₂ : ℕ) (T : List ℕ) : Bool :=
  (List.range m).all fun y => tget T 3 y 3 == 0 &&
    [(0, 3), (1, 0), (2, 1), (1, 2), (3, 1)].all fun p => locCheck (tlist m x₀ x₁ x₂ T p.1 p.2 y)

/-- Type of the column `c` among `q` columns. -/
def ctType (q c : ℕ) : ℕ := if c = 0 then 0 else if c = q - 1 then 3 else if c % 2 = 1 then 1 else 2

/-- **Column tables.** Let `n = q m` with `q ≥ 5` odd and `gcd(a, q) = 1`. If a table for
`(m, x₀, x₁, x₂)` passes `colCheck`, then `C_n(q x₀, q x₁, q x₂, a)` has ecd index 5.

**列の表。** `n = q m`、`q ≥ 5` は奇数、`gcd(a, q) = 1` とする。`(m, x₀, x₁, x₂)` の表が `colCheck` を
通れば、`C_n(q x₀, q x₁, q x₂, a)` の ecd 指数は5である。 -/
theorem ecdIndexEq_of_columnTable {n q m a x₀ x₁ x₂ : ℕ} [NeZero n] (hn : n = q * m) (hq : 5 ≤ q)
    (hqo : q % 2 = 1) (hm : 0 < m) (ha : Nat.Coprime a q) (h0 : x₀ ≤ m) (h1 : x₁ ≤ m) (h2 : x₂ ≤ m)
    (T : List ℕ) (hT : colCheck m x₀ x₁ x₂ T = true)
    (hinj : Function.Injective ![q * x₀, q * x₁, q * x₂, a])
    (hJ : GoodJumps n (Finset.univ.image ![q * x₀, q * x₁, q * x₂, a])) :
    EcdIndexEq (C n (Finset.univ.image ![q * x₀, q * x₁, q * x₂, a])) 5 := by
  have : NeZero m := ⟨by lia⟩
  obtain ⟨X, Y, hX, -, hb, hc, hc0⟩ := exists_coords (k := n) (d := q) (L := m) (a := a) (b := q)
    (s := a) hn (by lia) hm (by rw [hn, Nat.gcd_comm]; exact Nat.gcd_eq_left (Dvd.intro _ rfl)) ha
    (mul_comm _ _)
  simp only [colCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hT
  refine ecdIndexEq_of_digits _ hinj hJ
    (fun i v => tget T (ctType q (X v)) (Y v).val i.val) (fun v => ?_)
  have hy := ZMod.val_lt (Y v)
  have hrow : ∀ x ≤ m, X (v - ((q * x : ℕ) : ZMod n)) = X v ∧
      (Y (v - ((q * x : ℕ) : ZMod n))).val = ((Y v).val + (m - x)) % m := by
    intro x hx
    have := hb v x
    rw [show ((q * x : ℕ) : ZMod n) = (x : ZMod n) * q by push_cast; ring]
    exact ⟨this.1, by rw [this.2, val_sub_natCast _ hx]⟩
  have hlast : tget T (ctType q (X (v - (a : ℕ)))) (Y (v - (a : ℕ))).val 3 =
      tget T (if X v = 0 then 3 else ctType q (X v - 1)) (Y v).val 3 := by
    by_cases h : X v = 0
    · rw [(hc0 v h).1, if_pos h]
      have : ctType q (q - 1) = 3 := by unfold ctType; split_ifs <;> lia
      rw [this, (hT _ (ZMod.val_lt _)).1, (hT _ hy).1]
    · rw [(hc v h).1, (hc v h).2, if_neg h]
  have hlist : vlist ![q * x₀, q * x₁, q * x₂, a]
      (fun i v => tget T (ctType q (X v)) (Y v).val i.val) v =
      tlist m x₀ x₁ x₂ T (ctType q (X v)) (if X v = 0 then 3 else ctType q (X v - 1))
        (Y v).val := by
    have r0 := hrow x₀ h0
    have r1 := hrow x₁ h1
    have r2 := hrow x₂ h2
    simp only [vlist, tlist, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      r0.1, r0.2, r1.1, r1.2, r2.1, r2.2]
    rw [← hlast]; rfl
  rw [hlist]
  refine (hT _ hy).2 (ctType q (X v), if X v = 0 then 3 else ctType q (X v - 1)) ?_
  have hXv := hX v
  unfold ctType
  split_ifs <;> simp <;> lia

end EcdCirculants
