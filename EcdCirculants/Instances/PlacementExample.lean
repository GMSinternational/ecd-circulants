import EcdCirculants.Placement
import EcdCirculants.ThreeSquare

/-! An application of `ecdIndexEq_two_of_placement` (2026-12-23): four jumps congruent to
`1, 25, 5, 10` modulo `75`, for any odd multiple `n` of `75`.  The pair `(1, 25)` is connected over
`ℤ_75` with third class `{0, 1, 25, 26}`; `(5, 10) = 5 · (1, 2)` gives five copies of `C_15(1, 2)`,
translated by `1, 1, 0, 0, 0`. -/

namespace EcdCirculants

/-- If `75 ∣ n` and the jumps `a, b, p, q` of `C_n` are congruent to `1, 25, 5, 10` modulo `75`,
then `C_n(a, b, p, q)` has ecd index 5.

`75 ∣ n` で、`C_n` のジャンプ `a, b, p, q` が `75` を法として `1, 25, 5, 10` と合同なら、
`C_n(a, b, p, q)` の ecd 指数は5である。 -/
theorem ecdIndexEq_of_mod_75 {n a b p q : ℕ} [NeZero n] (hd : 75 ∣ n)
    (ha : (a : ZMod 75) = 1) (hb : (b : ZMod 75) = 25)
    (hp : (p : ZMod 75) = 5) (hq : (q : ZMod 75) = 10)
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (p, q)] x.1).1 else (![(a, b), (p, q)] x.1).2))
    (hJ : GoodJumps n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (p, q)] x.1).1 else (![(a, b), (p, q)] x.1).2))) :
    EcdIndexEq (C n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (p, q)] x.1).1 else (![(a, b), (p, q)] x.1).2))) 5 := by
  have F : PairColouring 75 (1, 25) (sqSet 25) := sqColouring (m := 25) (by norm_num) (by decide)
  have G := colourPair (n := 15) (a := 1) (b := 2) (by norm_num)
    (ZMod.unitOfCoprime 1 (by decide)) (ZMod.unitOfCoprime 2 (by decide))
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ecdIndexEq_two_of_placement (d := 75) (g := 1) (m := 75) (h := 5) (k := 15) hd rfl rfl
    (by norm_num) (by norm_num) F G (fun _ => 0) (fun i => if i < 2 then 1 else 0)
    (by unfold sqSet; decide +kernel)
    (by simpa using ha) (by simpa using hb) (by simpa using hp) (by simpa using hq) hinj hJ

/-- `C_75(1, 5, 10, 25)`: only one jump has order above 32, and `(5, 10)` is disconnected. -/
theorem ecdIndexEq_C75_1_5_10_25 : EcdIndexEq (C 75 {1, 5, 10, 25}) 5 := by
  have h := ecdIndexEq_of_mod_75 (n := 75) (a := 1) (b := 25) (p := 5) (q := 10) dvd_rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide⟩
  have e : (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(1, 25), (5, 10)] x.1).1 else (![(1, 25), (5, 10)] x.1).2)) =
      ({1, 5, 10, 25} : Finset ℕ) := by decide
  rw [e] at h
  exact h

end EcdCirculants
