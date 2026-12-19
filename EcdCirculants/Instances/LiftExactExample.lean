import EcdCirculants.LiftMain
import EcdCirculants.TwistedTorus
import EcdCirculants.StraightMain
import Mathlib.Tactic.IntervalCases

/-! Two more applications of `ecdIndexEq_two_of_lift_exact` (2026-12-19), found by
`computations/conjS/liftexact.py`.  In both, the twisted torus has `d` different from the gcd `g`
of the disconnected pair, so Theorem 8 does not apply, and the bound `8 · 4 < m` of Theorem 7
fails; the class `2` of the first pair is checked copy by copy (`decide +kernel`).  Neither set is
covered by the known results nor by Theorems 5 to 8. -/

namespace EcdCirculants

private instance neZero_3_35 : NeZero (3 * 35) := ⟨by norm_num⟩
private instance neZero_15_7 : NeZero (15 * 7) := ⟨by norm_num⟩

/-- `C_105(1, 3, 15, 30)`: pairs `(1, 3)` (twisted torus `d = 3`, `L = 35`, `w = c = 1`) and
`(15, 30) = 15 · (1, 2)`, fifteen copies of `C_7(1, 2)`. -/
theorem ecdIndexEq_C105_1_3_15_30 : EcdIndexEq (C 105 {1, 3, 15, 30}) 5 := by
  have F₀ := ttColouring (d := 3) (L := 35) (w := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have F₁ := colourPair (n := 7) (a := 1) (b := 2) (by norm_num) (ZMod.unitOfCoprime 1 (by decide))
    (ZMod.unitOfCoprime 2 (by decide)) (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ecdIndexEq_two_of_lift_exact (g := 15) (m := 7) (by norm_num) (by norm_num) F₀ F₁ (by
    intro i
    by_cases hi : i < 15
    · interval_cases i <;> decide +kernel
    · have e : ∀ w : ZMod (15 * 7), liftIdx 15 7 w ≠ i := fun w h =>
        hi (h ▸ Nat.mod_lt _ (by norm_num))
      exact ⟨0, fun z _ => by simp [Finset.filter_false_of_mem (fun w _ => e w)]⟩)
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 3 * 1), (15 * 1, 15 * 2)] x.1).1
      else (![(1, 3 * 1), (15 * 1, 15 * 2)] x.1).2)) = ({1, 3, 15, 30} : Finset ℕ) := by decide
  rw [e] at h
  exact h

private instance neZero_15_5 : NeZero (15 * 5) := ⟨by norm_num⟩
private instance neZero_3_25 : NeZero (3 * 25) := ⟨by norm_num⟩

/-- `C_75(1, 3, 6, 15)`: pairs `(1, 15)` (twisted torus `d = 15`, `L = 5`, `w = c = 1`) and
`(3, 6) = 3 · (1, 2)`, three copies of `C_25(1, 2)`. -/
theorem ecdIndexEq_C75_1_3_6_15 : EcdIndexEq (C 75 {1, 3, 6, 15}) 5 := by
  have F₀ := ttColouring (d := 15) (L := 5) (w := 1) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have F₁ := colourPair (n := 25) (a := 1) (b := 2) (by norm_num)
    (ZMod.unitOfCoprime 1 (by decide)) (ZMod.unitOfCoprime 2 (by decide))
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ecdIndexEq_two_of_lift_exact (g := 3) (m := 25) (by norm_num) (by norm_num) F₀ F₁ (by
    intro i
    by_cases hi : i < 3
    · interval_cases i <;> decide +kernel
    · have e : ∀ w : ZMod (3 * 25), liftIdx 3 25 w ≠ i := fun w h =>
        hi (h ▸ Nat.mod_lt _ (by norm_num))
      exact ⟨0, fun z _ => by simp [Finset.filter_false_of_mem (fun w _ => e w)]⟩)
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 15 * 1), (3 * 1, 3 * 2)] x.1).1
      else (![(1, 15 * 1), (3 * 1, 3 * 2)] x.1).2)) = ({1, 3, 6, 15} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
