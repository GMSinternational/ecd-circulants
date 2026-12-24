import EcdCirculants.BlockSmall
import EcdCirculants.Instances.BlockCheckA
import EcdCirculants.Instances.BlockCheckB
import EcdCirculants.Instances.BlockCheckC
import EcdCirculants.Instances.BlockCheckD
import EcdCirculants.Instances.BlockCheckE

/-!
# Four jumps in a subgroup of order 9, 11, 13 or 15 (`r = 3`)

For these orders `m`, every set of four jumps of `C_m` has a colouring whose last class is one
4-cycle (`Instances/BlockTables.lean`, 56 tables).  The kernel checks the tables and that no set is
missing.  With a pair that generates `ℤ_n` this gives ecd index 7 (`ecdIndexEq_of_small_quadruple`).
-/

namespace EcdCirculants

lemma blockTables15_ok : ∀ e ∈ blockTables15, RowsOk 15 e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  intro e he
  rw [← List.take_append_drop 12 blockTables15, List.mem_append,
    ← List.take_append_drop 12 (blockTables15.drop 12), List.mem_append] at he
  rcases he with he | he | he
  exacts [blockTables15_ok₁ e he, blockTables15_ok₂ e he, blockTables15_ok₃ e he]

lemma blockTables_complete :
    (∀ L ∈ (Finset.Icc 1 4).powersetCard 4, ∃ e ∈ blockTables9, e.1.toFinset = L) ∧
    (∀ L ∈ (Finset.Icc 1 5).powersetCard 4, ∃ e ∈ blockTables11, e.1.toFinset = L) ∧
    (∀ L ∈ (Finset.Icc 1 6).powersetCard 4, ∃ e ∈ blockTables13, e.1.toFinset = L) ∧
    (∀ L ∈ (Finset.Icc 1 7).powersetCard 4, ∃ e ∈ blockTables15, e.1.toFinset = L) := by
  decide +kernel

/-- Every set of 4 jumps of `C_m`, `m = 9, 11, 13, 15`, has a colouring with a last class on at
most 4 vertices. -/
theorem exists_quadColouring {m : ℕ} (hm : m ∈ [9, 11, 13, 15]) {L : Finset ℕ} (hL : L.card = 4)
    (hr : ∀ l ∈ L, 0 < l ∧ 2 * l < m) :
    ∃ S : Finset (ZMod m), S.card ≤ 4 ∧ Nonempty (BlockColouring m L 4 S) := by
  classical
  have hsub : ∀ k, m = 2 * k + 1 → L ∈ (Finset.Icc 1 k).powersetCard 4 := fun k hk =>
    Finset.mem_powersetCard.mpr
      ⟨fun l hl => Finset.mem_Icc.mpr (by have := hr l hl; lia), hL⟩
  obtain ⟨c9, c11, c13, c15⟩ := blockTables_complete
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · obtain ⟨e, he, rfl⟩ := c9 L (hsub 4 rfl)
    exact ⟨_, Finset.card_le_four, ⟨(blockTables9_ok e he).toBlock⟩⟩
  · obtain ⟨e, he, rfl⟩ := c11 L (hsub 5 rfl)
    exact ⟨_, Finset.card_le_four, ⟨(blockTables11_ok e he).toBlock⟩⟩
  · obtain ⟨e, he, rfl⟩ := c13 L (hsub 6 rfl)
    exact ⟨_, Finset.card_le_four, ⟨(blockTables13_ok e he).toBlock⟩⟩
  · obtain ⟨e, he, rfl⟩ := c15 L (hsub 7 rfl)
    exact ⟨_, Finset.card_le_four, ⟨(blockTables15_ok e he).toBlock⟩⟩

/-- **Four jumps in a subgroup of order 9, 11, 13 or 15.** Let `n = q m` with `q > 1` and
`m ∈ {9, 11, 13, 15}`. If four of the six jumps of `C_n(J)` are multiples `q l` and the other two
satisfy `gcd(n, a, b) = 1`, the ecd index is 7.

**位数 9, 11, 13, 15 の部分群に入る4つのジャンプ。** `n = q m`、`q > 1`、`m ∈ {9, 11, 13, 15}` と
する。`C_n(J)` の6つのジャンプのうち4つが `q` の倍数 `q l` で、残りの2つが `gcd(n, a, b) = 1` を
満たすなら、ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_small_quadruple {n q m a b : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (hm : m ∈ [9, 11, 13, 15]) {L : Finset ℕ} (hL : L.card = 4) (hab : a ≠ b)
    (hd : Disjoint (L.image (q * ·)) {a, b}) (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b}))
    (h : Nat.gcd (Nat.gcd n a) b = 1) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) 7 := by
  classical
  have hr : ∀ l ∈ L, 0 < l ∧ 2 * l < m := fun l hl => by
    have hmem : q * l ∈ L.image (q * ·) ∪ {a, b} :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)
    refine ⟨Nat.pos_of_mul_pos_left (hJ.pos _ hmem), ?_⟩
    have := hJ.lt _ hmem
    rw [hn, show 2 * (q * l) = q * (2 * l) by ring] at this
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨S, hS, ⟨F⟩⟩ := exists_quadColouring hm hL hr
  have hm9 : 9 ≤ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; lia
  have F' : BlockColouring m L L.card S := by rw [hL]; exact F
  have := ecdIndexEq_of_block_and_connected_pair hn hq1 hm9 hS F' hab hd hJ h
  rwa [hL] at this

/-- `C_65(5, 10, 15, 20, 1, 2)` has ecd index 7. -/
theorem ecdIndexEq_C65_1_2_5_10_15_20 : EcdIndexEq (C 65 {5, 10, 15, 20, 1, 2}) 7 :=
  ecdIndexEq_of_small_quadruple (n := 65) (q := 5) (m := 13) (a := 1) (b := 2)
    (L := {1, 2, 3, 4}) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by decide) ⟨by decide, by decide, by decide⟩ (by norm_num)

end EcdCirculants
