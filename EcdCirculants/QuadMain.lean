import EcdCirculants.BlockQuad
import EcdCirculants.BlockPair
import EcdCirculants.Instances.Quad17
import EcdCirculants.Instances.Quad19
import EcdCirculants.Instances.Quad21
import EcdCirculants.Instances.Quad23
import EcdCirculants.Instances.Quad25
import EcdCirculants.Instances.Quad27
import EcdCirculants.Instances.Quad29
import EcdCirculants.Instances.Quad31

/-!
# Four jumps in a subgroup of order at most 31 (`r = 3`)

Every connected set of four jumps of `C_m`, `9 ≤ m ≤ 31` odd, has a colouring whose last class lies
on at most 4 vertices (`exists_quadColouring_le`).  Together with the placement theorems this
settles six jumps of which four generate a subgroup of such an order:
`ecdIndexEq_of_medium_quadruple` (`m ≥ 17`) and `ecdIndexEq_of_small_quadruple_index`
(`m ≤ 15`).
-/

namespace EcdCirculants

/-- Every connected 8-regular circulant of odd order `9 ≤ m ≤ 31` has a local colouring with 4
classes and a last class on at most 4 vertices.

**位数 31 以下の8正則の巡回グラフ。** 奇数位数 `9 ≤ m ≤ 31` の連結な8正則の巡回グラフは、どれも、
4 個の類と、4 点以下に収まる最後の類による局所的な彩色を持つ。 -/
theorem exists_quadColouring_le {m : ℕ} (hmo : m % 2 = 1) (h9 : 9 ≤ m) (h31 : m ≤ 31)
    {L : Finset ℕ} (hL : L.card = 4) (hr : ∀ l ∈ L, 0 < l ∧ 2 * l < m)
    (hcon : ∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1) :
    ∃ S : Finset (ZMod m), S.card ≤ 4 ∧ Nonempty (BlockColouring m L 4 S) := by
  by_cases h15 : m ≤ 15
  · refine exists_quadColouring ?_ hL hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]; lia
  · have hm : m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨ m = 29 ∨ m = 31 := by lia
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_quad_of_certs (k := 8) rfl _ quadCerts17_ok quadCerts17_cover hL hr hcon
    · exact exists_quad_of_certs (k := 9) rfl _ quadCerts19_ok quadCerts19_cover hL hr hcon
    · exact exists_quad_of_certs (k := 10) rfl _ quadCerts21_ok quadCerts21_cover hL hr hcon
    · exact exists_quad_of_certs (k := 11) rfl _ quadCerts23_ok quadCerts23_cover hL hr hcon
    · exact exists_quad_of_certs (k := 12) rfl _ quadCerts25_ok quadCerts25_cover hL hr hcon
    · exact exists_quad_of_certs (k := 13) rfl _ quadCerts27_ok quadCerts27_cover hL hr hcon
    · exact exists_quad_of_certs (k := 14) rfl _ quadCerts29_ok quadCerts29_cover hL hr hcon
    · exact exists_quad_of_certs (k := 15) rfl _ quadCerts31_ok quadCerts31_cover hL hr hcon

/-- The jumps of a block `q · L` are smaller than half the order of the subgroup. -/
lemma block_bounds {n q m : ℕ} (hn : n = q * m) {L K : Finset ℕ}
    (hJ : GoodJumps n (L.image (q * ·) ∪ K)) : ∀ l ∈ L, 0 < l ∧ 2 * l < m := fun l hl => by
  have hmem : q * l ∈ L.image (q * ·) ∪ K :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)
  refine ⟨Nat.pos_of_mul_pos_left (hJ.pos _ hmem), ?_⟩
  have := hJ.lt _ hmem
  rw [hn, show 2 * (q * l) = q * (2 * l) by ring] at this
  exact Nat.lt_of_mul_lt_mul_left this

/-- **Four jumps that generate a subgroup of order 17 to 31.** Let `n = q m` be odd with
`17 ≤ m ≤ 31`. If four of the six jumps of `C_n(J)` generate the subgroup of order `m`, and the other
two generate a subgroup of order greater than 16, the ecd index is 7.

**位数 17 から 31 の部分群を生成する4つのジャンプ。** `n = q m` を奇数とし、`17 ≤ m ≤ 31` とする。
`C_n(J)` の6つのジャンプのうち4つが位数 `m` の部分群を生成し、残りの2つが位数が 16 より大きい
部分群を生成するなら、ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_medium_quadruple {n q m a b : ℕ} (hn : n = q * m) (h17 : 17 ≤ m)
    (h31 : m ≤ 31) {L : Finset ℕ} (hL : L.card = 4)
    (hcon : ∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1) (hab : a ≠ b)
    (hd : Disjoint (L.image (q * ·)) {a, b}) (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b}))
    (h : 16 < n / Nat.gcd (Nat.gcd n a) b) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) 7 := by
  have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hn ▸ hJ.odd)).2)
  obtain ⟨S, hS, ⟨F⟩⟩ := exists_quadColouring_le hmo (by lia) h31 hL (block_bounds hn hJ) hcon
  have F' : BlockColouring m L L.card S := by rw [hL]; exact F
  have := ecdIndexEq_of_block_and_pair hn (by lia) hS F' hab hd hJ h
  rwa [hL] at this

/-- **Four jumps that generate a subgroup of order 9 to 31, the pair of index `h`.** Let `n = q m`
be odd with `q > 1` and `9 ≤ m ≤ 31`. If four of the six jumps generate the subgroup of order `m`,
the other two generate the subgroup of index `h`, `gcd(h, q) = 1`, and `q > 3 (h - 1)` or
`q > 2 h` with `a` or `b` coprime to `q`, the ecd index is 7.

**位数 9 から 31 の部分群を生成する4つのジャンプと、指数 `h` の対。** `n = q m` を奇数とし、`q > 1`、
`9 ≤ m ≤ 31` とする。6つのジャンプのうち4つが位数 `m` の部分群を、残りの2つが指数 `h` の部分群を
生成し、`gcd(h, q) = 1` であるとする。`q > 3 (h - 1)` であるか、または `q > 2 h` で `a, b` の一方が
`q` と互いに素なら、ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_small_quadruple_index {n q m a b h : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (h9 : 9 ≤ m) (h31 : m ≤ 31) {L : Finset ℕ} (hL : L.card = 4)
    (hcon : ∀ t, t ∣ m → (∀ l ∈ L, t ∣ l) → t = 1) (hab : a ≠ b)
    (hd : Disjoint (L.image (q * ·)) {a, b}) (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b}))
    (hh : h = Nat.gcd (Nat.gcd n a) b) (hc : Nat.Coprime h q)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime a q ∨ Nat.Coprime b q)) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) 7 := by
  have hmo : m % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_mul.mp (hn ▸ hJ.odd)).2)
  obtain ⟨S, hS, ⟨F⟩⟩ := exists_quadColouring_le hmo h9 h31 hL (block_bounds hn hJ) hcon
  have F' : BlockColouring m L L.card S := by rw [hL]; exact F
  have := ecdIndexEq_of_block_and_index_pair hn hq1 h9 hS F' hab hd hJ hh hc hq
  rwa [hL] at this

end EcdCirculants
