import EcdCirculants.TwistedMain
import Mathlib.Data.Fin.VecNotation

/-! An application of `ecdIndexEq_of_unit_third_twisted_pairs`: the 8-regular circulant
`C_75(1, 2, 5, 25)` has ecd index `5`.  Pairs `(1, 25)` (a unit and `75/3`, class `2` on 4
vertices) and `(2, 5)` (twisted torus with `d = 5`, `L = 15`, `w = 8`: `5 ≡ 2 · 5 · 8 mod 75`,
class `2` on 8 vertices).  In each of the three pairings some pair has quotient `3`
(`(1, 25)` or `(2, 25)`) or is disconnected (`(5, 25)`), so the support-8 results of earlier work
do not apply, and neither do `ecdIndexEq_of_unit_or_third_pairs` (the pair `(2, 5)` is neither) nor
the coprime results. -/

namespace EcdCirculants

theorem ecdIndexEq_C75_1_2_5_25 : EcdIndexEq (C 75 {1, 2, 5, 25}) 5 := by
  have h := ecdIndexEq_of_unit_third_twisted_pairs (n := 75) (r := 2) (by decide)
    ![(1, 25), (2, 5)] (by decide) ⟨by decide, by decide, by decide⟩
    (fun i => by
      fin_cases i
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨5, 15, 8, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩))
    (by decide) (by decide)
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 25), (2, 5)] x.1).1 else (![(1, 25), (2, 5)] x.1).2)) =
      ({1, 2, 5, 25} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
