import EcdCirculants.Instances.SmallCheck
import Mathlib.Data.Finset.Sort

/-!
# Conjecture 5 of Diko–Mazák for `r = 2`

`ecdIndexEq_eight_regular`: every connected 8-regular circulant of odd order has ecd index 5.
`ecdIndexEq_eight_regular_or` leaves nine orders `n ≤ 45`; they are settled by `allCovered`.
-/

namespace EcdCirculants

/-- The nine small orders. -/
theorem ecdIndexEq_of_smallOrders {n : ℕ} {J : Finset ℕ} (hn : n ∈ smallOrders)
    (hJ : GoodJumps n J) (hcard : J.card = 4) (hconn : (C n J).Connected) :
    EcdIndexEq (C n J) 5 := by
  -- the jumps in increasing order
  obtain ⟨a, b, c, e, hab, hbc, hce, rfl⟩ :
      ∃ a b c e : ℕ, a < b ∧ b < c ∧ c < e ∧ J = {a, b, c, e} := by
    have hlt : ∀ i j : Fin 4, i < j → J.orderEmbOfFin hcard i < J.orderEmbOfFin hcard j :=
      fun i j h => (J.orderEmbOfFin hcard).strictMono h
    refine ⟨J.orderEmbOfFin hcard 0, J.orderEmbOfFin hcard 1, J.orderEmbOfFin hcard 2,
      J.orderEmbOfFin hcard 3, hlt 0 1 (by decide), hlt 1 2 (by decide), hlt 2 3 (by decide), ?_⟩
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ J hcard]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Finset.mem_insert, Finset.mem_singleton]
    simp [eq_comm]
  have hcon := fun t (ht : t ∣ n) (h : ∀ j ∈ ({a, b, c, e} : Finset ℕ), t ∣ j) =>
    eq_one_of_connected hJ hconn ht h
  clear hconn hcard
  have ha0 : 0 < a := hJ.pos _ (by simp)
  have he2 : 2 * e < n := hJ.lt _ (by simp)
  have hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) e = 1 := by
    have e1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) e
    have e2 := e1.trans (Nat.gcd_dvd_left _ _)
    have e3 := e2.trans (Nat.gcd_dvd_left _ _)
    refine hcon _ (e3.trans (Nat.gcd_dvd_left _ _)) fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    exacts [e3.trans (Nat.gcd_dvd_right _ _), e2.trans (Nat.gcd_dvd_right _ _),
      e1.trans (Nat.gcd_dvd_right _ _), Nat.gcd_dvd_right _ _]
  have hcov := allCovered hn
  simp only [allCoveredB, List.all_eq_true, List.mem_range] at hcov
  have h := hcov e (by lia) c hce b hbc a hab
  have ha0' : (a == 0) = false := by simp; lia
  rw [ha0', Bool.false_or] at h
  simp only [coveredB, Bool.or_eq_true, hg, bne_self_eq_false, Bool.false_eq_true, false_or] at h
  have gc : ∀ t, t ∣ n → t ∣ a → t ∣ b → t ∣ c → t ∣ e → t = 1 := by
    intro t h0 h1 h2 h3 h4
    refine hcon t h0 fun j hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have tri : ∀ x y z w : ℕ, ({x, y, z, w} : Finset ℕ) = {a, b, c, e} → x < y → y < z →
      w ≠ x → w ≠ y → w ≠ z →
      (∀ t, t ∣ n → t ∣ x → t ∣ y → t ∣ z → t ∣ w → t = 1) → tripleB n x y z = true →
      EcdIndexEq (C n {a, b, c, e}) 5 := by
    intro x y z w hs h1 h2 h3 h4 h5 hc hB
    simp only [tripleB, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hB
    rw [← hs] at hJ ⊢
    refine ecdIndexEq_of_small_triple hB.1 hJ h1.ne (h1.trans h2).ne h2.ne h3 h4 h5 hB.2 ?_
    have e1 := Nat.gcd_dvd_left (Nat.gcd (Nat.gcd (Nat.gcd n x) y) z) w
    have e2 := e1.trans (Nat.gcd_dvd_left _ _)
    have e3 := e2.trans (Nat.gcd_dvd_left _ _)
    exact hc _ (e3.trans (Nat.gcd_dvd_left _ _)) (e3.trans (Nat.gcd_dvd_right _ _))
      (e2.trans (Nat.gcd_dvd_right _ _)) (e1.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
  have big : ∀ x y z w : ℕ, ({x, y, z, w} : Finset ℕ) = {a, b, c, e} → x ≠ y → x ≠ z → x ≠ w →
      y ≠ z → y ≠ w → z ≠ w → largeB n x y z w = true → EcdIndexEq (C n {a, b, c, e}) 5 := by
    intro x y z w hs h1 h2 h3 h4 h5 h6 hB
    simp only [largeB, Bool.and_eq_true, decide_eq_true_eq] at hB
    rw [← hs] at hJ ⊢
    exact ecdIndexEq_of_large_pairs hJ h1 h2 h3 h4 h5 h6 hB.1 hB.2
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact big a b c e rfl (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) h
  · exact big a c b e (by ext; simp; tauto) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) h
  · exact big a e b c (by ext; simp; tauto) (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) h
  · exact tri a b c e rfl hab hbc (by lia) (by lia) (by lia) gc h
  · exact tri a b e c (by ext; simp; tauto) hab (by lia) (by lia) (by lia) (by lia)
      (fun t h0 h1 h2 h3 h4 => gc t h0 h1 h2 h4 h3) h
  · exact tri a c e b (by ext; simp; tauto) (by lia) hce (by lia) (by lia) (by lia)
      (fun t h0 h1 h2 h3 h4 => gc t h0 h1 h4 h2 h3) h
  · exact tri b c e a (by ext; simp; tauto) hbc hce (by lia) (by lia) (by lia)
      (fun t h0 h1 h2 h3 h4 => gc t h0 h4 h1 h2 h3) h
  · obtain ⟨⟨m, L, rows⟩, hmem, hx⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, -, hlen, hx⟩ := hx
    obtain ⟨u, -, hu⟩ := List.any_eq_true.mp hx
    have hR := ecdIndexEq_of_mem_smallCerts hmem
    rw [hlen] at hR
    simpa using ecdIndexEq_of_unitB (by lia) hu hR

/-- **Conjecture 5 of Diko and Mazák for `r = 2`.** Every connected 8-regular circulant `C_n(J)`
of odd order has ecd index 5.

**Diko–Mazák の予想5の `r = 2` の場合。** 奇数位数の連結な8正則の巡回グラフ `C_n(J)` の ecd 指数は、
すべて5である。 -/
theorem ecdIndexEq_eight_regular {n : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 4) (hconn : (C n J).Connected) : EcdIndexEq (C n J) 5 :=
  (ecdIndexEq_eight_regular_or hJ hcard hconn).elim id fun h =>
    ecdIndexEq_of_smallOrders h hJ hcard hconn

end EcdCirculants
