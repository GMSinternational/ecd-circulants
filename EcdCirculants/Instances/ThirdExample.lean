import EcdCirculants.ThreeMain
import Mathlib.Data.Fin.VecNotation

/-! An application of `ecdIndexEq_of_unit_or_third_pairs`: the 8-regular circulant
`C_69(1, 2, 4, 23)` has ecd index `5`.  The jump `23 = 69/3` is not a unit; pairs `(2, 4)` (units)
and `(1, 23)`.  Every pairing contains a pair with the jump `23`, whose quotient `69/23 = 3` is
excluded by the support-8 constructions of earlier work; `69` is not prime and not all jumps
are units. -/

namespace EcdCirculants

theorem ecdIndexEq_C69_1_2_4_23 : EcdIndexEq (C 69 {1, 2, 4, 23}) 5 := by
  have h := ecdIndexEq_of_unit_or_third_pairs (n := 69) (r := 2) (by decide) ![(2, 4), (1, 23)]
    (by decide) ⟨by decide, by decide, by decide⟩
    (fun i => by fin_cases i <;> decide) (by decide) (by decide)
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(2, 4), (1, 23)] x.1).1 else (![(2, 4), (1, 23)] x.1).2)) =
      ({1, 2, 4, 23} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants

namespace EcdCirculants

/-- `C_69(1, 2, 3, 23)`: pairs `(1, 2)` (units) and `(3, 23)` (`3 ∣ 3`, `gcd(3, 23) = 1`).  This
exercises the branch `3 ∣ a` of `ecdIndexEq_of_unit_or_third_pairs`.  It is not a new case: the
pair `(3, 23)` is also handled by the support-8 twisted-torus construction applied to the jump `3`
(`gcd(69, 3) = 3`, `69/3 = 23 ≥ 5`). -/
theorem ecdIndexEq_C69_1_2_3_23 : EcdIndexEq (C 69 {1, 2, 3, 23}) 5 := by
  have h := ecdIndexEq_of_unit_or_third_pairs (n := 69) (r := 2) (by decide) ![(1, 2), (3, 23)]
    (by decide) ⟨by decide, by decide, by decide⟩
    (fun i => by fin_cases i <;> decide) (by decide) (by decide)
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 2), (3, 23)] x.1).1 else (![(1, 2), (3, 23)] x.1).2)) =
      ({1, 2, 3, 23} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
