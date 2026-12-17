import EcdCirculants.LiftTwisted

/-! An application of Theorem 8 (`ecdIndexEq_of_twisted_and_disconnected_units`): the 8-regular
circulant `C_69(1, 3, 6, 9)` has ecd index `5`.  Pairs `(1, 3)` (twisted torus, `d = 3`, `L = 23`,
`w = 1`) and `(6, 9) = 3 · (2, 3)` (three copies of `C_23(2, 3)`); `3 · 4 < 23`.  Not covered by
the known results nor by Theorems 5, 6 and 7. -/

namespace EcdCirculants

private instance neZero_3_23 : NeZero (3 * 23) := ⟨by norm_num⟩

theorem ecdIndexEq_C69_1_3_6_9 : EcdIndexEq (C 69 {1, 3, 6, 9}) 5 := by
  have h := ecdIndexEq_of_twisted_and_disconnected_units (d := 3) (L := 23) (a := 1) (b := 3)
    (w := 1) (a' := 2) (b' := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 3), (3 * 2, 3 * 3)] x.1).1
      else (![(1, 3), (3 * 2, 3 * 3)] x.1).2)) = ({1, 3, 6, 9} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
