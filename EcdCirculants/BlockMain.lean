import EcdCirculants.Blocks
import EcdCirculants.BlockShifts
import EcdCirculants.EightRegular
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Blocks of jumps with large subgroups, for general `r`

`ecdIndexEq_of_block_orders`: the jumps split into `p` blocks, each with a colouring whose last
class lives on at most 4 vertices of every coset.  The orders of the generated subgroups need to
exceed `16 (p - 1)`, and all but one of them `32 (p - 2)`.  The bounds depend on the number of
blocks, not on `r`.  `ecdIndexEq_of_pair_orders` is the case where every block is a pair.
-/

namespace EcdCirculants

/-- **Blocks with large subgroups.** Let the jumps of `C_n(J)` be the disjoint union of blocks
`g i · L i`, `n = g i * m i`, where `C_{m i}(L i)` has a local colouring with `|L i|` classes and a
last class on at most 4 vertices. If every `m i` exceeds `16 (p - 1)` and all but at most one exceed
`32 (p - 2)`, where `p` is the number of blocks, the ecd index is `|J| + 1`.

**大きい部分群を生成する組。** `C_n(J)` のジャンプが、互いに交わらない `p` 個の組 `g i · L i`
（`n = g i * m i`）に分かれ、`C_{m i}(L i)` に、`|L i|` 個の類と、4 点以下に収まる最後の類による
局所的な彩色があるとする。どの `m i` も `16 (p - 1)` より大きく、一つを除いて `32 (p - 2)` より
大きいなら、ecd 指数は `|J| + 1` である。 -/
theorem ecdIndexEq_of_block_orders {n p : ℕ} [NeZero n] (g m : Fin p → ℕ)
    (hn : ∀ i, n = g i * m i) (L : Fin p → Finset ℕ) (S : ∀ i, Finset (ZMod (m i)))
    (hS : ∀ i, (S i).card ≤ 4) (F : ∀ i, BlockColouring (m i) (L i) (L i).card (S i))
    (hL : ∀ i i', i ≠ i' → Disjoint ((L i).image (g i * ·)) ((L i').image (g i' * ·)))
    (hJ : GoodJumps n (Finset.univ.biUnion fun i => (L i).image (g i * ·)))
    (hne : (Finset.univ.biUnion fun i => (L i).image (g i * ·)).Nonempty) (i₀ : Fin p)
    (h0 : ∀ i, 16 * (p - 1) < m i) (h1 : ∀ i, i ≠ i₀ → 32 * (p - 2) < m i) :
    EcdIndexEq (C n (Finset.univ.biUnion fun i => (L i).image (g i * ·)))
      ((Finset.univ.biUnion fun i => (L i).image (g i * ·)).card + 1) := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := i₀.isLt; lia⟩
  have hg : ∀ i, 0 < g i := fun i => Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn i, h])
  have hm : ∀ i, NeZero (m i) := fun i => ⟨fun h => NeZero.ne n (by simp [hn i, h])⟩
  let τ := Tuple.sort g
  have hτ : Monotone (g ∘ τ) := Tuple.monotone_sort g
  let σ : ℕ → Fin (q + 1) := fun i => τ ⟨min i q, by lia⟩
  have hσ : ∀ i : Fin (q + 1), σ i = τ i := fun i => by
    simp only [σ]; congr 1; ext; simp; lia
  have hmono : ∀ j i, j < i → i ≤ q → g (σ j) ≤ g (σ i) := fun j i hji _ =>
    hτ (Fin.mk_le_mk.mpr (by lia))
  have hsum : ∀ i, ∑ j ∈ Finset.range i, (S (σ j)).card ≤ i * 4 := fun i => by
    simpa using Finset.sum_le_card_nsmul (Finset.range i) (fun j => (S (σ j)).card) 4
      fun j _ => hS _
  obtain ⟨t, ht⟩ := exists_block_shifts (fun i => g (σ i)) (fun i => m (σ i)) (fun i => S (σ i))
    (fun i => hn _) (fun i => hg _) q hmono
    (by
      intro i hi
      have hb : 32 * (q + 1 - 2) < m (σ i) := by
        by_cases h : σ i = i₀
        · have hne : σ q ≠ i₀ := fun h' => by
            have := congrArg Fin.val (τ.injective (h.trans h'.symm))
            simp only at this
            lia
          refine (h1 _ hne).trans_le ?_
          have h2 := hmono i q hi le_rfl
          have h3 : g (σ i) * m (σ i) = g (σ q) * m (σ q) := (hn _).symm.trans (hn _)
          by_contra hlt
          push Not at hlt
          exact absurd h3 (Nat.mul_lt_mul_of_le_of_lt h2 hlt (hg _)).ne
        · exact h1 _ h
      have h4 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hsum i)) (hS (σ i))
      lia)
    (by
      have h4 := Nat.mul_le_mul (hsum q) (hS (σ q))
      have := h0 (σ q)
      lia)
  let G := fun i : Fin (q + 1) => ((F (σ i)).exists_placed (hn (σ i)) (t i)).some
  have hset : (Finset.univ.biUnion fun i : Fin (q + 1) => (L (σ i)).image (g (σ i) * ·)) =
      Finset.univ.biUnion fun i => (L i).image (g i * ·) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hσ]
    exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨i, hi⟩ => ⟨τ.symm i, by simpa using hi⟩⟩
  rw [← hset] at hJ hne ⊢
  refine ecdIndexEq_of_blocks _ _ _ G
    (fun i => Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left (hg _) h)
    (fun i i' h => hL _ _ (by rw [hσ, hσ]; exact fun e => h (τ.injective e))) hJ hne ?_
  have hlt : ∀ i i' : Fin (q + 1), i.val < i'.val → ∀ w : ZMod n,
      ((w.val / g (σ i) : ℕ) : ZMod (m (σ i))) - t i (w.val % g (σ i)) ∈ S (σ i) →
      ((w.val / g (σ i') : ℕ) : ZMod (m (σ i'))) - t i' (w.val % g (σ i')) ∉ S (σ i') :=
    fun i i' h w hw => ht i i' h (by lia) w.val (ZMod.val_lt w) hw
  intro i i' hii
  rw [Finset.disjoint_left]
  intro w hw hw'
  have a1 := (Finset.mem_filter.mp hw).2
  have a2 := (Finset.mem_filter.mp hw').2
  rcases Nat.lt_or_gt_of_ne (fun h => hii (Fin.ext h)) with h | h
  · exact hlt i i' h w a1 a2
  · exact hlt i' i h w a2 a1

/-- **Pairs with large subgroups.** Let `r ≥ 2` and let the `2r` jumps of `C_n(J)` split into `r`
pairs. If every pair generates a subgroup of order greater than `16 (r - 1)`, and all but at most
one of order greater than `32 (r - 2)`, the ecd index is `2r + 1`. For `r = 3` the condition is
that all orders exceed `32`.

**大きい部分群を生成する対。** `r ≥ 2` とし、`C_n(J)` の `2r` 個のジャンプが `r` 組の対に分かれると
する。どの対の生成する部分群の位数も `16 (r - 1)` より大きく、一つを除いて `32 (r - 2)` より
大きいなら、ecd 指数は `2r + 1` である。`r = 3` では、条件は、どの位数も 32 より大きいことである。 -/
theorem ecdIndexEq_of_pair_orders {n r : ℕ} (hr : 2 ≤ r) (a b : Fin r → ℕ)
    (hab : ∀ i, a i ≠ b i)
    (hd : ∀ i i', i ≠ i' → Disjoint ({a i, b i} : Finset ℕ) {a i', b i'})
    (hJ : GoodJumps n (Finset.univ.biUnion fun i => {a i, b i})) (i₀ : Fin r)
    (h0 : ∀ i, 16 * (r - 1) < n / Nat.gcd (Nat.gcd n (a i)) (b i))
    (h1 : ∀ i, i ≠ i₀ → 32 * (r - 2) < n / Nat.gcd (Nat.gcd n (a i)) (b i)) :
    EcdIndexEq (C n (Finset.univ.biUnion fun i => {a i, b i})) (2 * r + 1) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hma : ∀ i, a i ∈ Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ) := fun i =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
  have hmb : ∀ i, b i ∈ Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ) := fun i =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
  choose g m a₁ b₁ hg hn _ ha hb hne S hS F using fun i => exists_component hno (hab i)
    (hJ.pos _ (hma i)) (hJ.lt _ (hma i)) (hJ.pos _ (hmb i)) (hJ.lt _ (hmb i))
    (by have := h0 i; lia)
  have hg0 : ∀ i, 0 < g i := fun i =>
    Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn i, h])
  have hm : ∀ i, n / Nat.gcd (Nat.gcd n (a i)) (b i) = m i := fun i => by
    rw [← hg i]; conv_lhs => rw [hn i]
    exact Nat.mul_div_cancel_left _ (hg0 i)
  have himg : ∀ i, ({a₁ i, b₁ i} : Finset ℕ).image (g i * ·) = {a i, b i} := fun i => by
    rw [Finset.image_insert, Finset.image_singleton, ← ha i, ← hb i]
  have hc2 : ∀ i, ({a₁ i, b₁ i} : Finset ℕ).card = 2 := fun i => Finset.card_pair (hne i)
  have hF : ∀ i, Nonempty (BlockColouring (m i) {a₁ i, b₁ i} ({a₁ i, b₁ i} : Finset ℕ).card
      (S i)) := fun i => by rw [hc2 i]; exact (F i).map PairColouring.toBlock
  have hcard : (Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ)).card = 2 * r := by
    rw [Finset.card_biUnion fun i _ i' _ h => hd i i' h]
    simp [Finset.card_pair (hab _), mul_comm]
  have := ecdIndexEq_of_block_orders g m hn (fun i => {a₁ i, b₁ i}) S hS
    (fun i => (hF i).some) (by simpa only [himg] using hd) (by simpa only [himg] using hJ)
    (by simp only [himg]; exact ⟨_, hma i₀⟩) i₀ (fun i => by rw [← hm i]; exact h0 i)
    (fun i h => by rw [← hm i]; exact h1 i h)
  simpa only [himg, hcard] using this

end EcdCirculants
