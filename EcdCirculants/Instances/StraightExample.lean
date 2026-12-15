import EcdCirculants.StraightMain
import Mathlib.Data.Fin.VecNotation

/-! An application of `ecdIndexEq_of_unit_pairs`: the 12-regular circulant
`C_47(1, 2, 3, 4, 5, 9)` has ecd index `7`. All jumps are units modulo the prime `47` and
`47 > 16 · 2`. No split of these jumps into three pairs satisfies the parity condition of
`ecdIndexEq_of_t19_pairs` (checked by enumerating the 15 pairings), so that theorem does not apply.
Here `47 > 43` (beyond the certificates), `47 ≤ 36 (r - 1) = 72` and `47 ≤ 64 (r - 1) = 128`. -/

namespace EcdCirculants

theorem ecdIndexEq_C47_1_2_3_4_5_9 : EcdIndexEq (C 47 {1, 2, 3, 4, 5, 9}) 7 := by
  have h := ecdIndexEq_of_unit_pairs (n := 47) (r := 3) (by decide) ![(1, 2), (3, 4), (5, 9)]
    (by decide) ⟨by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)
  have e : (Finset.univ.image (fun x : Fin 3 × Bool =>
      if x.2 then (![(1, 2), (3, 4), (5, 9)] x.1).1 else (![(1, 2), (3, 4), (5, 9)] x.1).2)) =
      ({1, 2, 3, 4, 5, 9} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
