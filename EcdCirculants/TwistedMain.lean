import EcdCirculants.ThreeMain
import EcdCirculants.TwistedPair

/-!
# Units, thirds and twisted-torus pairs

If the `2r` jumps split into `r` pairs, each a pair of units, a pair `(a, n/3)` as in
`ecdIndexEq_of_unit_or_third_pairs`, or a twisted-torus pair (`a` a unit, `n = d L` with `d ≥ 3`
and `L ≥ 5` odd, `b ≡ a d w (mod n)` with `0 < w ≤ L` coprime to `L`), and `64 (r - 1) < n`, then
`C_n(J)` has ecd index `2r + 1`.  Every pair gets a local 3-colouring with class `2` on at most
`8` vertices, and rotation merging applies.
-/

namespace EcdCirculants

section

variable {n : ℕ} [NeZero n]

/-- The twisted-torus condition on a pair `(a, b)` of jumps of `C_n`. -/
def TwistedPairCond (n a b : ℕ) : Prop :=
  ∃ d L w : ℕ, d * L = n ∧ 3 ≤ d ∧ d % 2 = 1 ∧ 5 ≤ L ∧ L % 2 = 1 ∧ 0 < w ∧ w ≤ L ∧
    Nat.Coprime w L ∧ Nat.Coprime a n ∧
    ((b : ℕ) : ZMod n) = (a : ZMod n) * ((d * w : ℕ) : ZMod n)

/-- **Theorem 6 (units, thirds and twisted-torus pairs).** Let `n ≥ 15` be odd with
`64 (r - 1) < n`. If the `2r` jumps split into `r` pairs, each as in Theorem 5 or a twisted-torus
pair `(a, b)` (`a` a unit, `n = d L` with odd `d ≥ 3` and odd `L ≥ 5`, `b ≡ a d w (mod n)` with
`0 < w ≤ L` coprime to `L`), then `C_n(J)` has ecd index `2r + 1`.

**定理6（可逆な数の対、`n/3` を含む対、ねじれた円環の対）。** `n` を15以上の奇数とし、
`64 (r - 1) < n` とする。`2r` 個のジャンプが `r` 組の対に分かれ、各対が定理5の対か、ねじれた円環の
対 `(a, b)`（`a` は可逆、`n = d L` で `d ≥ 3` と `L ≥ 5` は奇数、`b ≡ a d w (mod n)` で
`0 < w ≤ L` は `L` と互いに素）なら、`C_n(J)` の ecd 指数は `2r + 1` である。 -/
theorem ecdIndexEq_of_unit_third_twisted_pairs {r : ℕ} (hr : 1 ≤ r) (P : Fin r → ℕ × ℕ)
    (hinj : Function.Injective (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))
    (hJ : GoodJumps n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)))
    (hpair : ∀ i, ((P i).1.Coprime n ∧ (P i).2.Coprime n) ∨
      (3 * (P i).2 = n ∧ (P i).1.Coprime (P i).2 ∧ ((P i).1.Coprime 3 ∨ 39 ≤ n)) ∨
      TwistedPairCond n (P i).1 (P i).2)
    (hn : 15 ≤ n) (hbig : 64 * (r - 1) < n) :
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
  have hex : ∀ i, ∃ S : Finset (ZMod n), S.card ≤ 8 ∧ Nonempty (PairColouring n (P i) S) := by
    intro i
    rcases hpair i with h | h | ⟨d, L, w, hdL, hd, hdo, hL, hLo, hw0, hw, hwL, hcop, hb⟩
    · obtain ⟨S, hS, hF⟩ := exists_pairColouring_unit_or_third (P i) (hab i) (hA i) (hB i) hnodd
        hn (Or.inl h)
      exact ⟨S, hS.trans (by norm_num), hF⟩
    · obtain ⟨S, hS, hF⟩ := exists_pairColouring_unit_or_third (P i) (hab i) (hA i) (hB i) hnodd
        hn (Or.inr h)
      exact ⟨S, hS.trans (by norm_num), hF⟩
    · have hab' := hab i
      generalize P i = p at hab' hcop hb ⊢
      obtain ⟨p1, p2⟩ := p
      simp only at hab' hcop hb ⊢
      subst hdL
      obtain ⟨S, hS, hF⟩ := exists_pairColouring_twisted hd hdo hL hLo hw0 hw hwL hcop hab' hb
      exact ⟨S, hS, hF⟩
  choose S hS F using hex
  obtain ⟨t, ht⟩ := exists_disjoint_translates (c := 8) S hS (by lia)
  exact ecdIndexEq_merge hr P S (fun i => (F i).some) t hinj hJ ht

end

end EcdCirculants
