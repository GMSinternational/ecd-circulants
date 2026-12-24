import EcdCirculants.Blocks

/-!
# Block colourings from tables

`RowsOk` states the conditions of `BlockColouring` for four jumps with a table of colours, in a
form that the kernel can decide.
-/

namespace EcdCirculants

/-- The forward colouring given by rows of colours, one row for each jump of `J`. -/
def rowColour {m : ℕ} (J : List ℕ) (R : List (List ℕ)) (j : ℕ) (w : ZMod m) :
    Option (Fin 4) × Bool :=
  let c := (R.getD (J.idxOf j) []).getD w.val 0
  (if h : c / 2 < 4 then some ⟨c / 2, h⟩ else none, c % 2 = 1)

/-- The conditions of `BlockColouring` for `rowColour`. -/
def RowsOk (m : ℕ) (J : List ℕ) (a b : ℕ) (R : List (List ℕ)) : Prop :=
  let f := rowColour (m := m) J R
  (∀ w, ∀ j ∈ J, ∀ σ, ∃ j' ∈ J, ∃ σ', (j', σ') ≠ (j, σ) ∧ (hc f w j' σ').1 = (hc f w j σ).1) ∧
  (∀ w, ∀ j ∈ J, ∀ j' ∈ J, ∀ σ σ', (j, σ) ≠ (j', σ') →
    (hc f w j σ).1 = (hc f w j' σ').1 → (hc f w j σ).2 ≠ (hc f w j' σ').2) ∧
  (∀ w, ∀ j ∈ J, ∀ σ, (hc f w j σ).1 = none →
    w ∈ ({0, (a : ZMod m), (a : ZMod m) + b, (b : ZMod m)} : Finset (ZMod m)))

instance (m : ℕ) [NeZero m] (J : List ℕ) (a b : ℕ) (R : List (List ℕ)) :
    Decidable (RowsOk m J a b R) := by
  unfold RowsOk; infer_instance

/-- The block colouring of a checked table. -/
def RowsOk.toBlock {m a b : ℕ} {J : List ℕ} {R : List (List ℕ)} (h : RowsOk m J a b R) :
    BlockColouring m J.toFinset 4
      {0, (a : ZMod m), (a : ZMod m) + b, (b : ZMod m)} where
  f := rowColour J R
  partner := fun w j hj σ => by
    obtain ⟨j', hj', h'⟩ := h.1 w j (List.mem_toFinset.mp hj) σ
    exact ⟨j', List.mem_toFinset.mpr hj', h'⟩
  distinct := fun w j hj j' hj' => h.2.1 w j (List.mem_toFinset.mp hj) j' (List.mem_toFinset.mp hj')
  support := fun w j hj => h.2.2 w j (List.mem_toFinset.mp hj)

end EcdCirculants
