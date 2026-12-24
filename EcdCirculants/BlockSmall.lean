import EcdCirculants.BlockExample

/-!
# A block in a small subgroup and a pair that generates everything

`n = q m`, and the block `q · L` lies in the subgroup `H` of order `m`.  If the pair `a, b`
generates `ℤ_n` and `q > 1`, then `a` and `b` are not both in `H`, so every coset of `H` contains
at most two of the vertices `0, a, a + b, b`.  A 4-cycle of the block can therefore be placed in
every coset as soon as `m ≥ 9` (`ecdIndexEq_of_block_and_connected_pair`).
-/

namespace EcdCirculants

/-- Two blocks whose last classes do not meet. -/
theorem ecdIndexEq_of_two_blocks {n c₁ c₂ : ℕ} [NeZero n] {K₁ K₂ : Finset ℕ}
    {S₁ S₂ : Finset (ZMod n)} (F₁ : BlockColouring n K₁ c₁ S₁) (F₂ : BlockColouring n K₂ c₂ S₂)
    (h₁ : K₁.card = c₁) (h₂ : K₂.card = c₂) (hK : Disjoint K₁ K₂) (hS : Disjoint S₁ S₂)
    (hJ : GoodJumps n (K₁ ∪ K₂)) (hne : (K₁ ∪ K₂).Nonempty) :
    EcdIndexEq (C n (K₁ ∪ K₂)) (c₁ + c₂ + 1) := by
  classical
  let K : Fin 2 → Finset ℕ := ![K₁, K₂]
  let c : Fin 2 → ℕ := ![c₁, c₂]
  let S : Fin 2 → Finset (ZMod n) := ![S₁, S₂]
  let F : ∀ i, BlockColouring n (K i) (c i) (S i) :=
    Fin.cases F₁ (Fin.cases F₂ fun i => i.elim0)
  have hU : Finset.univ.biUnion K = K₁ ∪ K₂ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_union]
    rfl
  have := ecdIndexEq_of_blocks K c S F (Fin.forall_fin_two.mpr ⟨h₁, h₂⟩)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => hK⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => hK.symm, fun h => absurd rfl h⟩⟩)
    (by rw [hU]; exact hJ) (by rw [hU]; exact hne)
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => hS⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => hS.symm, fun h => absurd rfl h⟩⟩)
  rwa [hU, Finset.card_union_of_disjoint hK, h₁, h₂] at this

/-- **A block in a small subgroup and a sparse block.** Let `n = q m`, and let `C_m(L)` have a
local colouring with `c₁` classes and a last class in `S`. Let the other jumps `K₂` have a block
colouring on `ℤ_n` whose last class lies in `A`. If every residue class modulo `q` contains fewer
than `m / |S|` vertices of `A`, the two blocks can be merged. Both blocks may have any size.

**小さい部分群に入る組と、まばらな組。** `n = q m` とし、`C_m(L)` に、`c₁` 個の類と、`S` に収まる
最後の類による局所的な彩色があるとする。残りのジャンプ `K₂` には、最後の類が `A` に収まる
`ℤ_n` 上の彩色があるとする。`q` を法とするどの剰余類でも、`A` の頂点の数が `m / |S|` より少ない
なら、2つの組を合併できる。どちらの組の大きさにも条件はない。 -/
theorem ecdIndexEq_of_block_and_sparse {n q m c₁ c₂ : ℕ} [NeZero n] [NeZero m] (hn : n = q * m)
    {L K₂ : Finset ℕ} {S : Finset (ZMod m)} {A : Finset (ZMod n)}
    (F : BlockColouring m L c₁ S) (G : BlockColouring n K₂ c₂ A)
    (h₁ : L.card = c₁) (h₂ : K₂.card = c₂)
    (hA : ∀ r, (A.filter fun w => w.val % q = r).card * S.card < m)
    (hd : Disjoint (L.image (q * ·)) K₂) (hJ : GoodJumps n (L.image (q * ·) ∪ K₂))
    (hne : (L.image (q * ·) ∪ K₂).Nonempty) :
    EcdIndexEq (C n (L.image (q * ·) ∪ K₂)) (c₁ + c₂ + 1) := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  let T : ℕ → Finset (ZMod m) := fun r =>
    (A.filter fun w => w.val % q = r).image fun w => ((w.val / q : ℕ) : ZMod m)
  have hT : ∀ r, (T r).card * S.card < m := fun r =>
    (Nat.mul_le_mul_right _ Finset.card_image_le).trans_lt (hA r)
  choose t ht using fun r => exists_translate_avoid (T r) S (hT r)
  obtain ⟨F'⟩ := F.exists_placed hn t
  have hc1 : (L.image (q * ·)).card = c₁ := by
    rw [← h₁]
    exact Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hq h
  refine ecdIndexEq_of_two_blocks F' G hc1 h₂ hd ?_ hJ hne
  rw [Finset.disjoint_left]
  intro w hw hwA
  have hw := (Finset.mem_filter.mp hw).2
  refine ht (w.val % q) _ hw ?_
  rw [sub_add_cancel]
  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, rfl⟩, rfl⟩

/-- If `q` does not divide both `a` and `b`, a residue class modulo `q` contains at most two of the
vertices `0, a, a + b, b`. -/
lemma square_coset_card {n q a b : ℕ} [NeZero n] (hq : q ∣ n) (h : ¬ (q ∣ a ∧ q ∣ b)) (r : ℕ) :
    (({0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} : Finset (ZMod n)).filter
      fun w => w.val % q = r).card ≤ 2 := by
  classical
  let φ := ZMod.castHom hq (ZMod q)
  have hφ : ∀ w : ZMod n, w.val % q = r → φ w = (r : ZMod q) := fun w hw => by
    have h1 : φ w = ((w.val : ℕ) : ZMod q) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      exact map_natCast φ _
    rw [h1, ← hw, ZMod.natCast_mod]
  have ha : φ a = (a : ZMod q) := map_natCast φ a
  have hb : φ b = (b : ZMod q) := map_natCast φ b
  suffices H : ∃ x y : ZMod n, (({0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} :
      Finset (ZMod n)).filter fun w => w.val % q = r) ⊆ {x, y} by
    obtain ⟨x, y, hxy⟩ := H
    exact (Finset.card_le_card hxy).trans Finset.card_le_two
  by_cases hqa : q ∣ a
  · have hb0 : (b : ZMod q) ≠ 0 := fun h0 => h ⟨hqa, (ZMod.natCast_eq_zero_iff b q).mp h0⟩
    refine ⟨if φ 0 = r then 0 else b, if φ a = r then a else a + b, fun w hw => ?_⟩
    obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
    have hr := hφ w hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl
    · simp [hr]
    · simp [hr]
    · right
      rw [if_neg]
      intro h1
      rw [map_add, h1, hb] at hr
      exact hb0 (by simpa using hr)
    · left
      rw [if_neg]
      intro h1
      rw [map_zero] at h1
      rw [hb, ← h1] at hr
      exact hb0 hr
  · have ha0 : (a : ZMod q) ≠ 0 := fun h0 => hqa ((ZMod.natCast_eq_zero_iff a q).mp h0)
    refine ⟨if φ 0 = r then 0 else a, if φ b = r then b else a + b, fun w hw => ?_⟩
    obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
    have hr := hφ w hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl
    · simp [hr]
    · left
      rw [if_neg]
      intro h1
      rw [map_zero] at h1
      rw [ha, ← h1] at hr
      exact ha0 hr
    · right
      rw [if_neg]
      intro h1
      rw [map_add, h1, ha] at hr
      exact ha0 (by simpa using hr)
    · simp [hr]

/-- **A block and a connected pair.** Let `n = q m` with `q > 1` and `m ≥ 9`. Suppose that `C_m(L)`
has a local colouring with `|L|` classes and a last class on at most 4 vertices, and that
`gcd(n, a, b) = 1`. Then `C_n(q L ∪ {a, b})` has ecd index `|L| + 3`. The orders of `a` and `b`
are not restricted, and `|L|` is arbitrary.

**一つの組と、全体を生成する対。** `n = q m`、`q > 1`、`m ≥ 9` とする。`C_m(L)` に、`|L|` 個の類と、
4 点以下に収まる最後の類による局所的な彩色があり、`gcd(n, a, b) = 1` なら、
`C_n(q L ∪ {a, b})` の ecd 指数は `|L| + 3` である。`a, b` の位数にも、`|L|` にも条件はない。 -/
theorem ecdIndexEq_of_block_and_connected_pair {n q m a b : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (hm : 9 ≤ m) {L : Finset ℕ} {S : Finset (ZMod m)} (hS : S.card ≤ 4)
    (F : BlockColouring m L L.card S) (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b})) (h : Nat.gcd (Nat.gcd n a) b = 1) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) (L.card + 3) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have hn9 : 9 ≤ n := hn ▸ hm.trans (Nat.le_mul_of_pos_left m (by lia))
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨by lia⟩
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
  obtain ⟨G⟩ := exists_squareColouring hno (by lia) hab (hJ.pos _ ma) (hJ.lt _ ma) (hJ.pos _ mb)
    (hJ.lt _ mb) h
  have hqn : q ∣ n := ⟨m, hn⟩
  have hnd : ¬ (q ∣ a ∧ q ∣ b) := fun hh => by
    have := Nat.dvd_gcd (Nat.dvd_gcd hqn hh.1) hh.2
    rw [h, Nat.dvd_one] at this
    lia
  exact ecdIndexEq_of_block_and_sparse hn F G.toBlock rfl (Finset.card_pair hab) (fun r => by
    have := Nat.mul_le_mul (square_coset_card hqn hnd r) hS
    lia) hd hJ ⟨a, ma⟩

end EcdCirculants
