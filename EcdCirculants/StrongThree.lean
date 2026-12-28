import EcdCirculants.StrongThreeSmall
import EcdCirculants.StrongTwoMain
import EcdCirculants.Instances.StrongA
import EcdCirculants.Instances.StrongB
import EcdCirculants.Instances.StrongC
import EcdCirculants.Instances.StrongD
import EcdCirculants.Instances.StrongE
import EcdCirculants.Instances.StrongF
import EcdCirculants.Instances.StrongG
import EcdCirculants.Instances.StrongH
import EcdCirculants.Instances.StrongEasy

/-!
# The property `AvoidsTwo` for six jumps, and Conjecture 5 for `r = 4` and large `n`

`strongFor_three`: for six connected jumps and every odd order, any two vertices can be avoided by the
last class of a colouring.

* `n ≤ 23`: `avoidsTwo_twelve_small`.
* `25 ≤ n ≤ 465` and `n = 945`: the checks in `Instances/Strong*.lean` and `avoidsTwo_of_strongCheck`.
* all other `n`: `avoidsTwo_twelve_large`.

With Theorem 15 this settles `r = 4` for all large `n` (`ecdIndexEq_sixteen_regular_large`).
-/

namespace EcdCirculants

/-- The checks cover all odd orders from 25 to 465, and 945. -/
lemma exists_strongCheck {n : ℕ} (hno : n % 2 = 1) (h25 : 25 ≤ n) (h : n ≤ 465 ∨ n = 945) :
    ∃ D G W H, strongCheck n D G W H = true := by
  have key : ∀ k ∈ 945 :: List.range 466, k % 2 = 1 → 25 ≤ k →
      k ∈ strongEasyOrders.map Prod.fst ∨ k ∈
        [945] ++
        [119, 153, 175, 189, 207, 273, 377] ++
        [85, 91, 135, 225, 253, 261, 333, 403, 429] ++
        [65, 77, 195, 221, 255, 275, 279, 315, 369] ++
        [115, 171, 203, 231, 247, 285, 325, 387, 435] ++
        [63, 105, 145, 161, 165, 297, 319, 341, 423] ++
        [45, 75, 95, 133, 143, 187, 299, 345, 441] ++
        [55, 99, 117, 155, 209, 217, 351, 455, 465] := by
    decide +kernel
  rcases key n (by rcases h with h | h <;> simp <;> lia) hno h25 with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, _, List.all_eq_true.mp strongEasyOrders_ok x hx⟩
  · simp only [List.mem_append] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
    exacts [strongFileA n h, strongFileB n h, strongFileC n h, strongFileD n h, strongFileE n h,
      strongFileF n h, strongFileG n h, strongFileH n h]

/-- **Six jumps.** For six connected jumps and every odd order, the last class of a colouring can avoid
any two vertices.

**6つのジャンプ。** 奇数位数の連結な12正則の巡回グラフのすべてで、どの2頂点も、彩色の最後の類が
通らないようにできる。 -/
theorem strongFor_three : StrongFor 3 := by
  intro n J hJ hcard hg _
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  by_cases h23 : n ≤ 23
  · exact avoidsTwo_twelve_small hJ hcard hg h23
  by_cases h : n ≤ 465 ∨ n = 945
  · obtain ⟨D, G, W, H, hc⟩ := exists_strongCheck hno (by lia) h
    exact avoidsTwo_of_strongCheck hc hJ hcard hg
  · rw [not_or, not_le] at h
    exact avoidsTwo_twelve_large hJ hcard hg h.1 h.2

/-- **Conjecture 5 for `r = 4` and large `n`.** Every connected 16-regular circulant of odd order
`n ≥ orderBound 4` has ecd index 9.  The bound is explicit, but very large.

**`r = 4`、`n` が十分大きい場合の予想5。** 奇数位数 `n ≥ orderBound 4` の連結な16正則の巡回グラフの
ecd 指数は、すべて 9 である。下限は具体的な数だが、非常に大きい。 -/
theorem ecdIndexEq_sixteen_regular_large {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 8) (hconn : (C n J).Connected) (hN : orderBound 4 ≤ n) :
    EcdIndexEq (C n J) 9 := by
  refine ecdIndexEq_of_orderBound_le (r := 4) (by norm_num) (fun s h0 h4 => ?_) hJ hcard ?_ hN
  · have hs : s = 1 ∨ s = 2 ∨ s = 3 := by lia
    rcases hs with rfl | rfl | rfl
    exacts [strongFor_one, strongFor_two, strongFor_three]
  · refine eq_one_of_connected hJ hconn (Nat.gcd_dvd_left _ _) fun j hj =>
      (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) hj)

end EcdCirculants
