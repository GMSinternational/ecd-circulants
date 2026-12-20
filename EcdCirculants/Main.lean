import EcdCirculants.Homomorphism
import EcdCirculants.Triangles

/-!
# Main results

Partial results towards Conjecture 5 of A. Diko and J. Mazák, *Even cycle decompositions of small
regular graphs* (arXiv:2611.41240): every connected simple `4r`-regular circulant of odd order has
ecd index `2r + 1`, except `K_5`.

* `EcdCirculants.ecdIndexEq_of_hom` (Theorem 1): if `2r + 1 ∣ n` and all `2r` jumps are `≡ ±u`
  modulo `2r + 1` for a unit `u`, then `ecd(C_n(J)) = 2r + 1`.
* `EcdCirculants.ecdIndexEq_four_regular_of_three_dvd` (its case `r = 1`): if `3 ∣ n`,
  `3 ∤ a`, `3 ∤ b`, then `ecd(C_n(a, b)) = 3`.
* `EcdCirculants.ecdIndexEq_three_mul` (Theorem 2): `ecd(C_{3m}(1, m)) = 3` for every odd
  `m ≥ 3`.
-/

namespace EcdCirculants

/-- **Corollary (r = 1).** If `n` is odd, `3 ∣ n`, `0 < a < b < n/2` and `3 ∤ a`, `3 ∤ b`, then
the 4-regular circulant `C_n(a, b)` has ecd index `3`.

**系（`r = 1`）。** `n` が奇数で `3` が `n` を割り、`0 < a < b < n/2` で `a` と `b` が3で割り
切れないなら、4正則の巡回グラフ `C_n(a, b)` の ecd 指数は3である。 -/
theorem ecdIndexEq_four_regular_of_three_dvd {n a b : ℕ} (hn : Odd n) (h3 : 3 ∣ n)
    (ha : 0 < a) (hab : a < b) (hb : 2 * b < n) (ha3 : ¬ 3 ∣ a) (hb3 : ¬ 3 ∣ b) :
    EcdIndexEq (C n {a, b}) 3 := by
  have hJ : GoodJumps n {a, b} :=
    { odd := hn
      pos := by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; lia
      lt := by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; lia }
  have hpm : ∀ j : ℕ, ¬ 3 ∣ j → (j : ZMod (2 * 1 + 1)) = ((1 : ℕ) : ZMod (2 * 1 + 1)) ∨
      (j : ZMod (2 * 1 + 1)) = -((1 : ℕ) : ZMod (2 * 1 + 1)) := by
    intro j hj
    have h : j % 3 = 1 ∨ j % 3 = 2 := by lia
    have e : (j : ZMod 3) = ((j % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod j 3).symm
    rcases h with h | h
    · left; rw [e, h]
    · right; rw [e, h]; decide
  exact ecdIndexEq_of_hom (u := 1) hJ (Finset.card_pair (by lia)) le_rfl h3
    (Nat.coprime_one_left _)
    (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hpm j ha3
      · exact hpm j hb3)

end EcdCirculants
