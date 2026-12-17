import EcdCirculants.LiftMain
import EcdCirculants.TwistedTorus
import EcdCirculants.StraightMain
import Mathlib.Tactic.IntervalCases

/-! An application of `ecdIndexEq_two_of_lift`: the 8-regular circulant `C_65(1, 5, 10, 15)` has
ecd index `5`.  Every pairing contains a disconnected pair (`gcd(65, 10, 15) = 5`,
`gcd(65, 5, 15) = 5`, `gcd(65, 5, 10) = 5`), so the known results do not apply.  Pairs `(1, 5)`
(twisted torus `d = 5`, `L = 13`, `w = c = 1`; class `2` on at most 3 vertices of each residue
class mod 5) and `(10, 15) = 5 · (2, 3)`, five copies of `C_13(2, 3)` (pair of units, class `2` on
a 4-cycle); `3 · 4 < 13`. -/

namespace EcdCirculants

private instance neZero_5_13 : NeZero (5 * 13) := ⟨by norm_num⟩

theorem ecdIndexEq_C65_1_5_10_15 : EcdIndexEq (C 65 {1, 5, 10, 15}) 5 := by
  have F₀ := ttColouring (d := 5) (L := 13) (w := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have F₁ := colourPair (n := 13) (a := 2) (b := 3) (by norm_num) (ZMod.unitOfCoprime 2 (by decide))
    (ZMod.unitOfCoprime 3 (by decide)) (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ecdIndexEq_two_of_lift (g := 5) (m := 13) (by norm_num) (by norm_num) F₀ F₁ (by
    intro i
    by_cases hi : i < 5
    · interval_cases i <;> decide +kernel
    · have e : ∀ w : ZMod (5 * 13), liftIdx 5 13 w ≠ i := fun w h =>
        hi (h ▸ Nat.mod_lt _ (by norm_num))
      simp [Finset.filter_false_of_mem (fun w _ => e w)])
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 5 * 1), (5 * 2, 5 * 3)] x.1).1
      else (![(1, 5 * 1), (5 * 2, 5 * 3)] x.1).2)) = ({1, 5, 10, 15} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants

namespace EcdCirculants

private instance neZero_3_33 : NeZero (3 * 33) := ⟨by norm_num⟩

/-- `C_99(1, 3, 6, 9)` by Theorem 7: pairs `(1, 9)` (twisted torus, `d = 9`, `L = 11`, `w = 1`) and
`(3, 6) = 3 · (1, 2)` (three copies of `C_33(1, 2)`; `8 · 4 < 33`).  Not covered by the known
results nor by Theorems 5 and 6. -/
theorem ecdIndexEq_C99_1_3_6_9 : EcdIndexEq (C 99 {1, 3, 6, 9}) 5 := by
  have h := ecdIndexEq_of_pair_and_disconnected_units (g := 3) (m := 33) (a := 1) (b := 9)
    (a' := 1) (b' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨⟨9, 11, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩, by norm_num⟩)
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 9), (3 * 1, 3 * 2)] x.1).1
      else (![(1, 9), (3 * 1, 3 * 2)] x.1).2)) = ({1, 3, 6, 9} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants

namespace EcdCirculants

private instance neZero_7_11 : NeZero (7 * 11) := ⟨by norm_num⟩

/-- `C_77(1, 7, 14, 21)`: pairs `(1, 7)` (twisted torus `d = 7`, `L = 11`, `w = c = 1`) and
`(14, 21) = 7 · (2, 3)`, seven copies of `C_11(2, 3)`.  The count `3 · 4 < 11` fails, but in each
copy some translate of the 4-cycle misses the class `2` of the first pair (checked by `decide`).
Every pairing of these jumps contains a disconnected pair; not covered by the known results nor by
Theorems 5 to 8. -/
theorem ecdIndexEq_C77_1_7_14_21 : EcdIndexEq (C 77 {1, 7, 14, 21}) 5 := by
  have F₀ := ttColouring (d := 7) (L := 11) (w := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have F₁ := colourPair (n := 11) (a := 2) (b := 3) (by norm_num) (ZMod.unitOfCoprime 2 (by decide))
    (ZMod.unitOfCoprime 3 (by decide)) (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ecdIndexEq_two_of_lift_exact (g := 7) (m := 11) (by norm_num) (by norm_num) F₀ F₁ (by
    intro i
    by_cases hi : i < 7
    · interval_cases i <;> decide +kernel
    · have e : ∀ w : ZMod (7 * 11), liftIdx 7 11 w ≠ i := fun w h =>
        hi (h ▸ Nat.mod_lt _ (by norm_num))
      exact ⟨0, fun z _ => by simp [Finset.filter_false_of_mem (fun w _ => e w)]⟩)
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 7 * 1), (7 * 2, 7 * 3)] x.1).1
      else (![(1, 7 * 1), (7 * 2, 7 * 3)] x.1).2)) = ({1, 7, 14, 21} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
