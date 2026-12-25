import EcdCirculants.BlockMain
import EcdCirculants.VertexShifts

/-!
# Blocks of jumps: a condition on the sum of the indices

`ecdIndexEq_of_block_indices` weakens the condition of `ecdIndexEq_of_block_orders` on all blocks
but the last: instead of a lower bound `32 (p - 2)` on every order, it asks for a bound on sums of
indices, so that small orders of some blocks can be made up for by large orders of others.
-/

namespace EcdCirculants

/-- **Blocks with a bound on sums of indices.** Let the jumps of `C_n(J)` be the disjoint union of
blocks `g i · L i`, `i = 0, …, q`, `n = g i * m i`, where `C_{m i}(L i)` has a local colouring with
`|L i|` classes and a last class on at most 4 vertices. Let `g q` be the largest index, let
`16 q < m q`, and let `16 ∑_{j<i} (g i + g j) ≤ n` for `i < q`. Then the ecd index is `|J| + 1`.

**指数の和についての条件。** `C_n(J)` のジャンプが、互いに交わらない組 `g i · L i`
（`i = 0, …, q`、`n = g i * m i`）に分かれ、`C_{m i}(L i)` に、`|L i|` 個の類と、4 点以下に収まる
最後の類による局所的な彩色があるとする。`g q` が最大の指数で、`16 q < m q` であり、`i < q` に
ついて `16 ∑_{j<i} (g i + g j) ≤ n` なら、ecd 指数は `|J| + 1` である。 -/
theorem ecdIndexEq_of_block_indices {n q : ℕ} [NeZero n] (g m : Fin (q + 1) → ℕ)
    (hn : ∀ i, n = g i * m i) (L : Fin (q + 1) → Finset ℕ) (S : ∀ i, Finset (ZMod (m i)))
    (hS : ∀ i, (S i).card ≤ 4) (F : ∀ i, BlockColouring (m i) (L i) (L i).card (S i))
    (hL : ∀ i i', i ≠ i' → Disjoint ((L i).image (g i * ·)) ((L i').image (g i' * ·)))
    (hJ : GoodJumps n (Finset.univ.biUnion fun i => (L i).image (g i * ·)))
    (hne : (Finset.univ.biUnion fun i => (L i).image (g i * ·)).Nonempty)
    (hmax : ∀ i, g i ≤ g (Fin.last q)) (h0 : 16 * q < m (Fin.last q))
    (h1 : ∀ i, i ≠ Fin.last q → 16 * ∑ j ∈ Finset.Iio i, (g i + g j) ≤ n) :
    EcdIndexEq (C n (Finset.univ.biUnion fun i => (L i).image (g i * ·)))
      ((Finset.univ.biUnion fun i => (L i).image (g i * ·)).card + 1) := by
  classical
  have hg : ∀ i, 0 < g i := fun i => Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn i, h])
  have hm : ∀ i, NeZero (m i) := fun i => ⟨fun h => NeZero.ne n (by simp [hn i, h])⟩
  let σ : ℕ → Fin (q + 1) := fun i => ⟨min i q, by lia⟩
  have hσ : ∀ i : Fin (q + 1), σ i = i := fun i => by ext; simp [σ]; lia
  have hσq : σ q = Fin.last q := by ext; simp [σ]
  obtain ⟨t, ht⟩ := exists_block_shifts' (n := n) (fun i => g (σ i)) (fun i => m (σ i))
    (fun i => S (σ i)) (fun i => hn _) (fun i => hg _) q (fun j _ => hσq ▸ hmax _)
    (by
      intro i hi
      have hne' : σ i ≠ Fin.last q := fun h => by
        have := congrArg Fin.val h
        simp [σ] at this
        lia
      have h2 := h1 _ hne'
      have h3 : ∑ j ∈ Finset.Iio (σ i), (g (σ i) + g j) =
          ∑ j ∈ Finset.range i, (g (σ i) + g (σ j)) := by
        refine (Finset.sum_bij (fun j _ => σ j) (fun j hj => ?_) (fun j hj k hk h => ?_)
          (fun j hj => ?_) fun _ _ => rfl).symm
        · have := Finset.mem_range.mp hj
          simp [σ, Fin.lt_def]; lia
        · have := Finset.mem_range.mp hj
          have := Finset.mem_range.mp hk
          have := congrArg Fin.val h
          simp [σ] at this; lia
        · have := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
          simp only [σ] at this
          exact ⟨j, Finset.mem_range.mpr (by lia), hσ j⟩
      rw [h3, Finset.mul_sum] at h2
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using Nat.pos_of_ne_zero (NeZero.ne n)
      refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_range_iff.mpr hi0.ne') fun j _ => ?_) h2
      have h4 := Nat.mul_le_mul (hS (σ j)) (hS (σ i))
      have h5 := hg (σ i)
      have h6 := hg (σ j)
      calc (S (σ j)).card * (S (σ i)).card * (g (σ i) + g (σ j) - 1)
          ≤ 16 * (g (σ i) + g (σ j) - 1) := Nat.mul_le_mul_right _ h4
        _ < 16 * (g (σ i) + g (σ j)) := by lia)
    (by
      have hsum : ∑ j ∈ Finset.range q, (S (σ j)).card ≤ q * 4 := by
        simpa using Finset.sum_le_card_nsmul (Finset.range q) (fun j => (S (σ j)).card) 4
          fun j _ => hS _
      have h4 := Nat.mul_le_mul hsum (hS (σ q))
      have h5 : 16 * q < m (σ q) := hσq ▸ h0
      lia)
  let G := fun i : Fin (q + 1) => ((F (σ i)).exists_placed (hn (σ i)) (t i)).some
  have hset : (Finset.univ.biUnion fun i : Fin (q + 1) => (L (σ i)).image (g (σ i) * ·)) =
      Finset.univ.biUnion fun i => (L i).image (g i * ·) := by simp only [hσ]
  rw [← hset] at hJ hne ⊢
  refine ecdIndexEq_of_blocks _ _ _ G
    (fun i => Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left (hg _) h)
    (fun i i' h => hL _ _ (by rw [hσ, hσ]; exact h)) hJ hne ?_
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

/-- **Pairs with a bound on sums of indices.** Let the `2 (q + 1)` jumps of `C_n(J)`, `q ≥ 1`, split
into pairs `{a i, b i}` with indices `g i = gcd(n, a i, b i)`. Let `g q` be the largest, let
`16 q < n / g q`, and let `16 ∑_{j<i} (g i + g j) ≤ n` for `i < q`. Then the ecd index is
`2 (q + 1) + 1`.

**対の指数の和についての条件。** `C_n(J)` の `2 (q + 1)` 個（`q ≥ 1`）のジャンプが対 `{a i, b i}` に
分かれるとし、`g i = gcd(n, a i, b i)` とおく。`g q` が最大で、`16 q < n / g q` であり、`i < q` に
ついて `16 ∑_{j<i} (g i + g j) ≤ n` なら、ecd 指数は `2 (q + 1) + 1` である。 -/
theorem ecdIndexEq_of_pair_indices {n q : ℕ} (hq : 1 ≤ q) (a b : Fin (q + 1) → ℕ)
    (hab : ∀ i, a i ≠ b i)
    (hd : ∀ i i', i ≠ i' → Disjoint ({a i, b i} : Finset ℕ) {a i', b i'})
    (hJ : GoodJumps n (Finset.univ.biUnion fun i => {a i, b i}))
    (hmax : ∀ i, Nat.gcd (Nat.gcd n (a i)) (b i) ≤
      Nat.gcd (Nat.gcd n (a (Fin.last q))) (b (Fin.last q)))
    (h0 : 16 * q < n / Nat.gcd (Nat.gcd n (a (Fin.last q))) (b (Fin.last q)))
    (h1 : ∀ i, i ≠ Fin.last q → 16 * ∑ j ∈ Finset.Iio i,
      (Nat.gcd (Nat.gcd n (a i)) (b i) + Nat.gcd (Nat.gcd n (a j)) (b j)) ≤ n) :
    EcdIndexEq (C n (Finset.univ.biUnion fun i => {a i, b i})) (2 * (q + 1) + 1) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hma : ∀ i, a i ∈ Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ) := fun i =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
  have hmb : ∀ i, b i ∈ Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ) := fun i =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
  have h0' : ∀ i, 16 * q < n / Nat.gcd (Nat.gcd n (a i)) (b i) := fun i =>
    h0.trans_le (Nat.div_le_div_left (hmax i)
      (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))))
  choose g m a₁ b₁ hg hn _ ha hb hne S hS F using fun i => exists_component hno (hab i)
    (hJ.pos _ (hma i)) (hJ.lt _ (hma i)) (hJ.pos _ (hmb i)) (hJ.lt _ (hmb i))
    (by have := h0' i; lia)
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
  have hcard : (Finset.univ.biUnion fun i => ({a i, b i} : Finset ℕ)).card = 2 * (q + 1) := by
    rw [Finset.card_biUnion fun i _ i' _ h => hd i i' h]
    simp [Finset.card_pair (hab _), mul_comm]
  have := ecdIndexEq_of_block_indices g m hn (fun i => {a₁ i, b₁ i}) S hS
    (fun i => (hF i).some) (by simpa only [himg] using hd) (by simpa only [himg] using hJ)
    (by simp only [himg]; exact ⟨_, hma 0⟩) (by simpa only [hg] using hmax)
    (by rw [← hm]; exact h0) (by simpa only [hg] using h1)
  simpa only [himg, hcard] using this

end EcdCirculants
