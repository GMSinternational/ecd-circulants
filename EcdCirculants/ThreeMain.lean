import EcdCirculants.ThreePair
import EcdCirculants.ThreePairB
import EcdCirculants.StraightMain

/-!
# Pairs of units and pairs `(a, n/3)`

If the `2r` jumps split into `r` pairs, each either a pair of units or a pair `(a, n/3)` with
`gcd(a, n/3) = 1` (if `3 ∣ a`, also `n ≥ 39`), and `16 (r - 1) < n`, then `C_n(J)` has ecd index `2r + 1`.  Every pair gets a local
3-colouring with class `2` on at most `4` vertices (`colourPair`, `exists_pairColouring_third`,
`exists_pairColouring_third3`),
and rotation merging applies.
-/

namespace EcdCirculants

section

variable {n : ℕ} [NeZero n]

/-- One pair of units, or one pair `(a, n/3)`: class `2` on at most `4` vertices. -/
lemma exists_pairColouring_unit_or_third (p : ℕ × ℕ) (hab : p.1 ≠ p.2)
    (hA : 0 < p.1 ∧ 2 * p.1 < n) (hB : 0 < p.2 ∧ 2 * p.2 < n) (hnodd : n % 2 = 1) (hn : 15 ≤ n)
    (hpair : (p.1.Coprime n ∧ p.2.Coprime n) ∨
      (3 * p.2 = n ∧ p.1.Coprime p.2 ∧ (p.1.Coprime 3 ∨ 39 ≤ n))) :
    ∃ S : Finset (ZMod n), S.card ≤ 4 ∧ Nonempty (PairColouring n p S) := by
  classical
  rcases hpair with ⟨ha', hb⟩ | ⟨h3, hcop, hc3⟩
  · refine ⟨_, ?_, ⟨colourPair hab (ZMod.unitOfCoprime _ ha')
      (ZMod.unitOfCoprime _ hb) rfl rfl hA.1 hA.2 hB.1 hB.2 (by lia) hnodd⟩⟩
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  · have ha := hA
    obtain ⟨p1, p2⟩ := p
    simp only at h3 ha hcop hc3 ⊢
    subst h3
    have hdo : Odd p2 := by
      rcases Nat.even_or_odd p2 with ⟨k, hk⟩ | h
      · lia
      · exact h
    rcases hc3 with h13 | h39
    · exact exists_pairColouring_third (by lia) hdo ha.2 (Nat.Coprime.mul_right h13 hcop)
    · by_cases h3a : 3 ∣ p1
      · have h3d : ¬ 3 ∣ p2 := fun h => by
          have h1 := Nat.dvd_gcd h3a h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          have := Nat.dvd_one.mp h1
          lia
        exact exists_pairColouring_third3 (by lia) hdo h3d ha.1 ha.2 h3a hcop
      · have h13 : p1.Coprime 3 :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3a))
        exact exists_pairColouring_third (by lia) hdo ha.2 (Nat.Coprime.mul_right h13 hcop)

/-- **Theorem 5 (units and thirds).** Let `n ≥ 15` be odd with `16 (r - 1) < n`. If the `2r` jumps
split into `r` pairs, each either a pair of units modulo `n` or a pair `(a, n/3)` with
`gcd(a, n/3) = 1` (and `n ≥ 39` when `3 ∣ a`), then `C_n(J)` has ecd index `2r + 1`.

**定理5（可逆な数の対と、`n/3` を含む対）。** `n` を15以上の奇数とし、`16 (r - 1) < n` とする。
`2r` 個のジャンプが `r` 組の対に分かれ、各対が `n` を法として可逆な数の対か、`gcd(a, n/3) = 1` を
満たす対 `(a, n/3)`（`3` が `a` を割るときは `n ≥ 39`）なら、`C_n(J)` の ecd 指数は `2r + 1` である。 -/
theorem ecdIndexEq_of_unit_or_third_pairs {r : ℕ} (hr : 1 ≤ r) (P : Fin r → ℕ × ℕ)
    (hinj : Function.Injective (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))
    (hJ : GoodJumps n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)))
    (hpair : ∀ i, ((P i).1.Coprime n ∧ (P i).2.Coprime n) ∨
      (3 * (P i).2 = n ∧ (P i).1.Coprime (P i).2 ∧ ((P i).1.Coprime 3 ∨ 39 ≤ n)))
    (hn : 15 ≤ n) (hbig : 16 * (r - 1) < n) :
    EcdIndexEq (C n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))) (2 * r + 1) := by
  classical
  have hnodd : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hmem : ∀ x : Fin r × Bool, (if x.2 then (P x.1).1 else (P x.1).2) ∈ (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)) :=
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hA : ∀ i, 0 < (P i).1 ∧ 2 * (P i).1 < n := fun i =>
    ⟨hJ.pos _ (by simpa using hmem (i, true)), hJ.lt _ (by simpa using hmem (i, true))⟩
  have hB : ∀ i, 0 < (P i).2 ∧ 2 * (P i).2 < n := fun i =>
    ⟨hJ.pos _ (by simpa using hmem (i, false)), hJ.lt _ (by simpa using hmem (i, false))⟩
  have hab : ∀ i, (P i).1 ≠ (P i).2 := fun i h => by
    have := hinj (a₁ := (i, true)) (a₂ := (i, false)) (by simpa using h)
    simp at this
  have hex : ∀ i, ∃ S : Finset (ZMod n), S.card ≤ 4 ∧ Nonempty (PairColouring n (P i) S) :=
    fun i => exists_pairColouring_unit_or_third (P i) (hab i) (hA i) (hB i) hnodd hn (hpair i)
  choose S hS F using hex
  obtain ⟨t, ht⟩ := exists_disjoint_translates (c := 4) S hS (by lia)
  exact ecdIndexEq_merge hr P S (fun i => (F i).some) t hinj hJ ht

end

end EcdCirculants
