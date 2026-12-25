import EcdCirculants.LargeTwelve
import EcdCirculants.Instances.PackA
import EcdCirculants.Instances.PackB
import EcdCirculants.Instances.PackC
import EcdCirculants.Instances.PackD
import EcdCirculants.Instances.PackE
import EcdCirculants.Instances.PackF
import EcdCirculants.Instances.PackG
import EcdCirculants.Instances.PackH
import EcdCirculants.Instances.PackEasy
import EcdCirculants.Instances.R3.N013_00
import EcdCirculants.Instances.R3.N015_00

/-!
# Conjecture 5 of Diko–Mazák for 12-regular circulants (`r = 3`)

`ecdIndexEq_twelve_regular`: every connected 12-regular circulant of odd order has ecd index 7.

* `n > 465`, `n ≠ 945`: `ecdIndexEq_twelve_regular_large`.
* `17 ≤ n ≤ 465` and `n = 945`: the checks in `Instances/Pack*.lean` and
  `ecdIndexEq_of_orderCheck`.
* `n = 13, 15`: certificates.
-/

namespace EcdCirculants

/-- The checks cover all odd orders from 17 to 465, and 945. -/
lemma exists_orderCheck {n : ℕ} (hno : n % 2 = 1) (h17 : 17 ≤ n) (h : n ≤ 465 ∨ n = 945) :
    ∃ D G W H, orderCheck n D G W H = true := by
  have key : ∀ k ∈ 945 :: List.range 466, k % 2 = 1 → 17 ≤ k →
      k ∈ easyOrders.map Prod.fst ∨ k ∈
        [945] ++
        [63, 65, 119, 279, 429] ++
        [85, 91, 203, 253, 255, 273, 319, 345] ++
        [75, 117, 145, 187, 189, 207, 403, 435] ++
        [95, 133, 135, 217, 221, 285, 299, 315] ++
        [45, 105, 153, 155, 175, 209, 325, 465] ++
        [77, 143, 161, 165, 171, 225, 231, 275, 455] ++
        [55, 99, 115, 195, 247, 261, 297, 341, 351, 377] := by
    decide +kernel
  rcases key n (by rcases h with h | h <;> simp <;> lia) hno h17 with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact ⟨_, _, _, _, List.all_eq_true.mp easyOrders_ok x hx⟩
  · simp only [List.mem_append] at h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
    exacts [packA n h, packB n h, packC n h, packD n h, packE n h, packF n h, packG n h,
      packH n h]

/-- The graphs of order 13 and 15. -/
lemma ecdIndexEq_small {n : ℕ} {J : Finset ℕ} (hn : n = 13 ∨ n = 15) (hJ : GoodJumps n J)
    (hcard : J.card = 6) : EcdIndexEq (C n J) 7 := by
  have hsub : ∀ k, n = 2 * k + 1 → J ∈ (Finset.Icc 1 k).powersetCard 6 := fun k hk =>
    Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_Icc.mpr
      ⟨hJ.pos j hj, by have := hJ.lt j hj; lia⟩, hcard⟩
  rcases hn with rfl | rfl
  · have h : ∀ J ∈ (Finset.Icc 1 6).powersetCard 6, J = [1, 2, 3, 4, 5, 6].toFinset := by
      decide +kernel
    rw [h J (hsub 6 rfl)]
    exact R3.c13_1_2_3_4_5_6
  · have h : ∀ J ∈ (Finset.Icc 1 7).powersetCard 6, ∃ L : List ℕ, J = L.toFinset ∧
        ∃ u ∈ List.range 15, unitB 15 u L [1, 2, 3, 4, 5, 6] = true ∨
          unitB 15 u L [1, 2, 3, 4, 5, 7] = true ∨ unitB 15 u L [1, 2, 3, 4, 6, 7] = true := by
      intro J hJ
      have h7 : ∀ J ∈ (Finset.Icc 1 7).powersetCard 6, ∃ L ∈ [[1, 2, 3, 4, 5, 6],
          [1, 2, 3, 4, 5, 7], [1, 2, 3, 4, 6, 7], [1, 2, 3, 5, 6, 7], [1, 2, 4, 5, 6, 7],
          [1, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7]], J = L.toFinset ∧ ∃ u ∈ List.range 15,
          unitB 15 u L [1, 2, 3, 4, 5, 6] = true ∨ unitB 15 u L [1, 2, 3, 4, 5, 7] = true ∨
            unitB 15 u L [1, 2, 3, 4, 6, 7] = true := by
        decide +kernel
      obtain ⟨L, -, hL⟩ := h7 J hJ
      exact ⟨L, hL⟩
    obtain ⟨L, rfl, u, -, hu | hu | hu⟩ := h J (hsub 7 rfl)
    · exact ecdIndexEq_of_unitB (by norm_num) hu R3.c15_1_2_3_4_5_6
    · exact ecdIndexEq_of_unitB (by norm_num) hu R3.c15_1_2_3_4_5_7
    · exact ecdIndexEq_of_unitB (by norm_num) hu R3.c15_1_2_3_4_6_7

/-- **Conjecture 5 for `r = 3`.** Every connected 12-regular circulant of odd order has ecd
index 7.

**`r = 3` の予想5。** 奇数位数の連結な12正則の巡回グラフの ecd 指数は、すべて 7 である。 -/
theorem ecdIndexEq_twelve_regular {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 6) (hconn : (C n J).Connected) : EcdIndexEq (C n J) 7 := by
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have h13 : 13 ≤ n := by
    have hsub : J ⊆ Finset.Icc 1 (n / 2) := fun j hj =>
      Finset.mem_Icc.mpr ⟨hJ.pos j hj, by have := hJ.lt j hj; lia⟩
    have := Finset.card_le_card hsub
    rw [hcard, Nat.card_Icc] at this
    lia
  by_cases h17 : 17 ≤ n
  · by_cases h : n ≤ 465 ∨ n = 945
    · obtain ⟨D, G, W, H, hc⟩ := exists_orderCheck hno h17 h
      exact ecdIndexEq_of_orderCheck hc hJ hcard hconn
    · rw [not_or, not_le] at h
      exact ecdIndexEq_twelve_regular_large hJ hcard hconn h.1 h.2
  · exact ecdIndexEq_small (by lia) hJ hcard

end EcdCirculants
