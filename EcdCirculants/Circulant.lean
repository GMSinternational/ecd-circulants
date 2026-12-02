import EcdCirculants.LowerBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A framework for colouring circulants

`C n J` is the circulant `C_n(j_1, …, j_t)` on `ZMod n` with jumps `J`.  We assume `n` odd and
`0 < j < n / 2` for each jump, so that the graph is simple and `2 |J|`-regular.

An edge `{v, v + j}` is coloured by `g j v : Fin k × Bool` ("the forward edge of jump `j` at
`v`").  At a vertex `v`, the `2 |J|` incident edges are the *half-edges* `(j, true)` (the edge to
`v + j`, coloured `g j v`) and `(j, false)` (the edge to `v - j`, coloured `g j (v - j)`).  If at
every vertex every class is met by zero or two half-edges, carrying different bits, then the ecd
index of `C n J` is exactly `|J| + 1`.
-/

namespace EcdCirculants

open SimpleGraph

/-- The jump set of `C_n(J)` inside `ZMod n`. -/
def jumps (n : ℕ) (J : Finset ℕ) : Set (ZMod n) := (J.image (fun j : ℕ => (j : ZMod n)) : Set _)

/-- The circulant graph `C_n(J)`. -/
abbrev C (n : ℕ) (J : Finset ℕ) : SimpleGraph (ZMod n) := circulantGraph (jumps n J)

/-- Standing assumptions: `n` odd and `0 < j < n / 2` for every jump. -/
structure GoodJumps (n : ℕ) (J : Finset ℕ) : Prop where
  odd : Odd n
  pos : ∀ j ∈ J, 0 < j
  lt : ∀ j ∈ J, 2 * j < n

variable {n : ℕ} {J : Finset ℕ}

lemma C_adj_iff {u v : ZMod n} (hJ : GoodJumps n J) :
    (C n J).Adj u v ↔ ∃ j ∈ J, v = u + j ∨ v = u - j := by
  have hne : ∀ j ∈ J, (j : ZMod n) ≠ 0 := by
    intro j hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (hJ.pos j hj) h
    have := hJ.lt j hj
    lia
  simp only [C, circulantGraph_adj, jumps, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨-, ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩
    · exact ⟨j, hj, Or.inr (by rw [h]; ring)⟩
    · exact ⟨j, hj, Or.inl (by rw [h]; ring)⟩
  · rintro ⟨j, hj, h | h⟩
    · refine ⟨?_, Or.inr ⟨j, hj, by rw [h]; ring⟩⟩
      intro huv; apply hne j hj; rw [huv] at h; linear_combination -h
    · refine ⟨?_, Or.inl ⟨j, hj, by rw [h]; ring⟩⟩
      intro huv; apply hne j hj; rw [huv] at h; linear_combination h

/-- A half-edge at a vertex: a jump together with a direction. -/
abbrev HalfEdge (J : Finset ℕ) := J × Bool

/-- The neighbour of `v` along a half-edge. -/
def nbr (v : ZMod n) (h : HalfEdge J) : ZMod n := if h.2 then v + (h.1 : ℕ) else v - (h.1 : ℕ)

lemma natCast_inj_of_lt {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

lemma nbr_injective (hJ : GoodJumps n J) (v : ZMod n) : Function.Injective (nbr (J := J) v) := by
  rintro ⟨⟨j, hj⟩, s⟩ ⟨⟨j', hj'⟩, s'⟩ h
  have h1 := hJ.lt j hj
  have h2 := hJ.lt j' hj'
  have p1 := hJ.pos j hj
  have p2 := hJ.pos j' hj'
  cases s <;> cases s' <;> simp only [nbr, Bool.false_eq_true, ↓reduceIte] at h
  · have : (j : ZMod n) = j' := by linear_combination -h
    have := natCast_inj_of_lt (by lia) (by lia) this
    subst this; rfl
  · exfalso
    have : ((j + j' : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by lia) this
    lia
  · exfalso
    have : ((j + j' : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by lia) this
    lia
  · have : (j : ZMod n) = j' := by linear_combination h
    have := natCast_inj_of_lt (by lia) (by lia) this
    subst this; rfl

lemma adj_iff_exists_nbr (hJ : GoodJumps n J) {v w : ZMod n} :
    (C n J).Adj v w ↔ ∃ h : HalfEdge J, w = nbr v h := by
  rw [C_adj_iff hJ]
  constructor
  · rintro ⟨j, hj, h | h⟩
    · exact ⟨(⟨j, hj⟩, true), by simp [nbr, h]⟩
    · exact ⟨(⟨j, hj⟩, false), by simp [nbr, h]⟩
  · rintro ⟨⟨⟨j, hj⟩, s⟩, rfl⟩
    cases s
    · exact ⟨j, hj, Or.inr (by simp [nbr])⟩
    · exact ⟨j, hj, Or.inl (by simp [nbr])⟩

/-- The reverse half-edge. -/
def HalfEdge.rev (h : HalfEdge J) : HalfEdge J := (h.1, !h.2)

lemma nbr_nbr_rev (v : ZMod n) (h : HalfEdge J) : nbr (nbr v h) h.rev = v := by
  obtain ⟨j, s⟩ := h
  cases s <;> simp [nbr, HalfEdge.rev]

/-- The colour seen at `v` on a half-edge, given the forward colouring `g`. -/
def hcol {α : Type*} (g : ℕ → ZMod n → α) (v : ZMod n) (h : HalfEdge J) : α :=
  if h.2 then g h.1 v else g h.1 (v - (h.1 : ℕ))

lemma hcol_rev {α : Type*} (g : ℕ → ZMod n → α) (v : ZMod n) (h : HalfEdge J) :
    hcol g (nbr v h) h.rev = hcol g v h := by
  obtain ⟨j, s⟩ := h
  cases s <;> simp [hcol, nbr, HalfEdge.rev]

lemma val_sub_natCast {n : ℕ} [NeZero n] (v : ZMod n) {j : ℕ} (hj : j ≤ n) :
    (v - (j : ZMod n)).val = (v.val + (n - j)) % n := by
  have : v - (j : ZMod n) = ((v.val + (n - j) : ℕ) : ZMod n) := by
    push_cast [Nat.cast_sub hj, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  rw [this, ZMod.val_natCast]

section

variable [NeZero n]

lemma card_neighborFinset (hJ : GoodJumps n J) (v : ZMod n) [DecidableRel (C n J).Adj] :
    ((C n J).neighborFinset v).card = 2 * J.card := by
  classical
  have : (C n J).neighborFinset v = (Finset.univ : Finset (HalfEdge J)).image (nbr v) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    rw [adj_iff_exists_nbr hJ]
    exact ⟨fun ⟨h, hw⟩ => ⟨h, hw.symm⟩, fun ⟨h, hw⟩ => ⟨h, hw.symm⟩⟩
  rw [this, Finset.card_image_of_injective _ (nbr_injective hJ v), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  ring

lemma isRegular (hJ : GoodJumps n J) [DecidableRel (C n J).Adj] :
    (C n J).IsRegularOfDegree (2 * J.card) := fun v => by
  rw [← card_neighborFinset hJ v, card_neighborFinset hJ v]
  exact (card_neighborFinset hJ v).symm ▸ ((C n J).card_neighborFinset_eq_degree v).symm ▸ rfl

/-- **Framework theorem.** If the forward colouring `g` satisfies the local conditions at every
vertex, then `C_n(J)` has ecd index `|J| + 1`. -/
theorem ecdIndexEq_of_local (hJ : GoodJumps n J) (hJne : J.Nonempty)
    (g : ℕ → ZMod n → Fin (J.card + 1) × Bool)
    (hP : ∀ v (h : HalfEdge J), ∃ h', h' ≠ h ∧ (hcol g v h').1 = (hcol g v h).1)
    (hD : ∀ v (h h' : HalfEdge J), h ≠ h' → (hcol g v h).1 = (hcol g v h').1 →
      (hcol g v h).2 ≠ (hcol g v h').2) :
    EcdIndexEq (C n J) (J.card + 1) := by
  classical
  -- the half-edge from `v` to an adjacent `w`
  have hex : ∀ v w, (C n J).Adj v w → ∃ h : HalfEdge J, w = nbr v h :=
    fun v w hvw => (adj_iff_exists_nbr hJ).mp hvw
  let he : ∀ v w, (C n J).Adj v w → HalfEdge J := fun v w hvw => (hex v w hvw).choose
  have he_spec : ∀ v w (hvw : (C n J).Adj v w), w = nbr v (he v w hvw) :=
    fun v w hvw => (hex v w hvw).choose_spec
  have he_eq : ∀ v w (hvw : (C n J).Adj v w) (h : HalfEdge J), w = nbr v h → he v w hvw = h :=
    fun v w hvw h hw => nbr_injective hJ v ((he_spec v w hvw).symm.trans hw)
  let col : ZMod n → ZMod n → Fin (J.card + 1) × Bool := fun v w =>
    if hvw : (C n J).Adj v w then hcol g v (he v w hvw) else (0, false)
  have col_eq : ∀ v (h : HalfEdge J), col v (nbr v h) = hcol g v h := by
    intro v h
    have hadj : (C n J).Adj v (nbr v h) := (adj_iff_exists_nbr hJ).mpr ⟨h, rfl⟩
    simp only [col, dif_pos hadj, he_eq v _ hadj h rfl]
  have col_symm : ∀ v w, (C n J).Adj v w → col v w = col w v := by
    intro v w hvw
    obtain ⟨h, rfl⟩ := hex v w hvw
    have e1 : col (nbr v h) v = hcol g (nbr v h) h.rev := by
      have := col_eq (nbr v h) h.rev
      rwa [nbr_nbr_rev] at this
    rw [col_eq, e1, hcol_rev]
  let L : LocalColouring (C n J) (J.card + 1) :=
    { cls := fun v w => (col v w).1
      bit := fun v w => (col v w).2
      cls_symm := fun v w hvw => by rw [col_symm v w hvw]
      bit_symm := fun v w hvw => by rw [col_symm v w hvw]
      partner := by
        intro v w hvw
        obtain ⟨h, rfl⟩ := hex v w hvw
        obtain ⟨h', hne, hc⟩ := hP v h
        refine ⟨nbr v h', (adj_iff_exists_nbr hJ).mpr ⟨h', rfl⟩,
          fun heq => hne (nbr_injective hJ v heq), ?_⟩
        simp only [col_eq, hc]
      distinct := by
        intro v w w' hvw hvw' hne hc
        obtain ⟨h, rfl⟩ := hex v w hvw
        obtain ⟨h', rfl⟩ := hex v w' hvw'
        simp only [col_eq] at hc ⊢
        exact hD v h h' (fun heq => hne (by rw [heq])) hc }
  refine ⟨L.hasKEcd, fun k' hk' => ?_⟩
  exact le_of_hasKEcd (G := C n J) (d := J.card) (Finset.card_pos.mpr hJne) (isRegular hJ)
    (by rw [ZMod.card]; exact hJ.odd) hk'

end

end EcdCirculants
