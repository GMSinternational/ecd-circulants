import EcdCirculants.Theorem19
import Mathlib.Data.Fin.VecNotation

/-! An application of `ecdIndexEq_of_t19_pairs`: the 12-regular circulant `C_37(1, 2, 3, 4, 5, 6)`
has ecd index `7`. Its jumps split into the pairs `(1, 3)`, `(2, 6)`, `(4, 5)`, each satisfying the
parity condition of Theorem 19 of Diko–Mazák, and `37 > 16 · 2`. Here `n = 37 ≤ 36 (r - 1) = 72`
and `n ≤ 64 (r - 1) = 128`, so neither Corollary 24 of Diko–Mazák nor the large-order theorems of
tomato414941 apply. -/

namespace EcdCirculants

theorem ecdIndexEq_C37_1_to_6 : EcdIndexEq (C 37 {1, 2, 3, 4, 5, 6}) 7 := by
  have h := ecdIndexEq_of_t19_pairs (n := 37) (r := 3) (by decide) ![(1, 3), (2, 6), (4, 5)]
    (by decide) ⟨by decide, by decide, by decide⟩ (by decide) (by decide +kernel) (by decide)
  have e : (Finset.univ.image (fun x : Fin 3 × Bool =>
      if x.2 then (![(1, 3), (2, 6), (4, 5)] x.1).1 else (![(1, 3), (2, 6), (4, 5)] x.1).2)) =
      ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
