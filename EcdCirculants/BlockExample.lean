import EcdCirculants.BlockMain

/-!
# Four jumps in a small subgroup and one pair (`r = 3`)

`ecdIndexEq_of_quadruple_and_pair`: four jumps `q · L` inside a subgroup of order `m > 16`, for
which a colouring of `C_m(L)` with a small last class is known, and a pair that generates a
subgroup of order `> 16`.  `ecdIndexEq_of_seventeen`: the case `L = {1, 2, 3, 4}`, `m = 17`, for
every odd `q`.  In every splitting of these six jumps into pairs, one pair lies in the subgroup of
order 17, so the theorems about three pairs do not apply.
-/

namespace EcdCirculants

/-- **A block and a pair.** Let `n = q m`, `m > 16`. Suppose that `C_m(L)` has a local colouring with
`|L|` classes and a last class on at most 4 vertices, and that `a, b` generate a subgroup of order
greater than 16. Then `C_n(q L ∪ {a, b})` has ecd index `|L| + 3`.

**一つの組と一つの対。** `n = q m`、`m > 16` とする。`C_m(L)` に、`|L|` 個の類と、4 点以下に収まる
最後の類による局所的な彩色があり、`a, b` の生成する部分群の位数が 16 より大きいなら、
`C_n(q L ∪ {a, b})` の ecd 指数は `|L| + 3` である。 -/
theorem ecdIndexEq_of_block_and_pair {n q m a b : ℕ} (hn : n = q * m) (hm : 16 < m)
    {L : Finset ℕ} {S : Finset (ZMod m)} (hS : S.card ≤ 4) (F : BlockColouring m L L.card S)
    (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b}))
    (h : 16 < n / Nat.gcd (Nat.gcd n a) b) :
    EcdIndexEq (C n (L.image (q * ·) ∪ {a, b})) (L.card + 3) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hq : q ≠ 0 := fun h => NeZero.ne n (by simp [hn, h])
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
  obtain ⟨g, k, a₁, b₁, -, hgk, hk, ha, hb, hne, T, hT, ⟨G⟩⟩ := exists_component hno hab
    (hJ.pos _ ma) (hJ.lt _ ma) (hJ.pos _ mb) (hJ.lt _ mb) h
  have hc2 : ({a₁, b₁} : Finset ℕ).card = 2 := Finset.card_pair hne
  have G' : BlockColouring k {a₁, b₁} ({a₁, b₁} : Finset ℕ).card T := by
    rw [hc2]; exact G.toBlock
  have himg : ({a₁, b₁} : Finset ℕ).image (g * ·) = {a, b} := by
    rw [Finset.image_insert, Finset.image_singleton, ← ha, ← hb]
  let gg : Fin 2 → ℕ := ![q, g]
  let mm : Fin 2 → ℕ := ![m, k]
  let LL : Fin 2 → Finset ℕ := ![L, {a₁, b₁}]
  let SS : ∀ i, Finset (ZMod (mm i)) := Fin.cases S (Fin.cases T fun i => i.elim0)
  let FF : ∀ i, BlockColouring (mm i) (LL i) (LL i).card (SS i) :=
    Fin.cases F (Fin.cases G' fun i => i.elim0)
  have hU : (Finset.univ.biUnion fun i => (LL i).image (gg i * ·)) =
      L.image (q * ·) ∪ {a, b} := by
    rw [← himg]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Finset.mem_union]
    rfl
  have hcard : (L.image (q * ·) ∪ {a, b}).card = L.card + 2 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair hab,
      Finset.card_image_of_injective _ fun x y h =>
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h]
  have hd' : Disjoint (L.image (q * ·)) (({a₁, b₁} : Finset ℕ).image (g * ·)) := himg ▸ hd
  have := ecdIndexEq_of_block_orders gg mm (Fin.forall_fin_two.mpr ⟨hn, hgk⟩) LL SS
    (Fin.forall_fin_two.mpr ⟨hS, hT⟩) FF
    (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => hd'⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => hd'.symm, fun h => absurd rfl h⟩⟩)
    (by rw [hU]; exact hJ) (by rw [hU]; exact ⟨a, ma⟩) 0
    (Fin.forall_fin_two.mpr ⟨hm, hk⟩)
    (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => by change 32 * 0 < k; lia⟩)
  rwa [hU, hcard] at this

/-- The colours of the forward edges of `C_17(1, 2, 3, 4)`; class `c / 2`, bit `c % 2`. -/
def table17 : List (List ℕ) :=
  [[8, 0, 8, 1, 3, 6, 3, 6, 7, 6, 7, 6, 7, 6, 7, 5, 7],
   [9, 9, 6, 4, 7, 0, 4, 4, 2, 2, 4, 5, 5, 4, 2, 6, 4],
   [5, 5, 7, 0, 2, 5, 5, 5, 3, 3, 3, 4, 2, 1, 3, 3, 3],
   [4, 2, 2, 7, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 6]]

/-- The colouring of `table17`. -/
def f17 (j : ℕ) (w : ZMod 17) : Option (Fin 4) × Bool :=
  let c := (table17.getD (j - 1) []).getD w.val 0
  (if h : c / 2 < 4 then some ⟨c / 2, h⟩ else none, c % 2 = 1)

/-- `C_17(1, 2, 3, 4)` has a local colouring whose last class is the 4-cycle `0, 1, 3, 2`. -/
def colouring17 : BlockColouring 17 {1, 2, 3, 4} 4 {0, 1, 3, 2} where
  f := f17
  partner := by decide +kernel
  distinct := by decide +kernel
  support := by decide +kernel

/-- **An infinite family for `r = 3`.** For odd `q` and `n = 17 q`, if `a, b` are not multiples
`q, 2q, 3q, 4q` and generate a subgroup of order greater than 16, then
`C_n(q, 2q, 3q, 4q, a, b)` has ecd index 7.

**`r = 3` の無限族。** `q` を奇数、`n = 17 q` とする。`a, b` が `q, 2q, 3q, 4q` のどれでもなく、
位数が 16 より大きい部分群を生成するなら、`C_n(q, 2q, 3q, 4q, a, b)` の ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_seventeen {n q a b : ℕ} (hn : n = q * 17) (hab : a ≠ b)
    (hd : Disjoint (({1, 2, 3, 4} : Finset ℕ).image (q * ·)) {a, b})
    (hJ : GoodJumps n (({1, 2, 3, 4} : Finset ℕ).image (q * ·) ∪ {a, b}))
    (h : 16 < n / Nat.gcd (Nat.gcd n a) b) :
    EcdIndexEq (C n (({1, 2, 3, 4} : Finset ℕ).image (q * ·) ∪ {a, b})) 7 :=
  ecdIndexEq_of_block_and_pair hn (by norm_num) (by decide) colouring17 hab hd hJ h

/-- `C_51(1, 2, 3, 6, 9, 12)` has ecd index 7. -/
theorem ecdIndexEq_C51_1_2_3_6_9_12 : EcdIndexEq (C 51 {3, 6, 9, 12, 1, 2}) 7 :=
  ecdIndexEq_of_seventeen (n := 51) (q := 3) (a := 1) (b := 2) (by norm_num) (by norm_num)
    (by decide) ⟨by decide, by decide, by decide⟩ (by norm_num)

end EcdCirculants
