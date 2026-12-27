import EcdCirculants.EcdToLocal
import EcdCirculants.ThinPairs
import EcdCirculants.Pack

/-!
# Reduction to the jumps of small order

`n = q m`, and some of the jumps lie in the subgroup of order `m`.  If these jumps alone have an ecd
with one class more than their number, and the other jumps split into pairs that generate much larger
subgroups, the whole circulant has the ecd index predicted by Conjecture 5
(`ecdIndexEq_of_large_pairs_over`).
-/

namespace EcdCirculants

/-- Any number of blocks whose last classes do not meet form one block. -/
lemma exists_blockColouring_biUnion {n c : ℕ} (K : ℕ → Finset ℕ) (A : ℕ → Finset (ZMod n)) :
    ∀ p : ℕ, (∀ i < p, Nonempty (BlockColouring n (K i) c (A i))) →
      (∀ i < p, ∀ j < p, i ≠ j → Disjoint (K i) (K j)) →
      (∀ i < p, ∀ j < p, i ≠ j → Disjoint (A i) (A j)) →
      Nonempty (BlockColouring n ((Finset.range p).biUnion K) (p * c)
        ((Finset.range p).biUnion A)) := by
  classical
  intro p
  induction p with
  | zero =>
    intro _ _ _
    exact ⟨⟨fun _ _ => (none, false), fun w j hj => absurd hj (by simp),
      fun w j hj => absurd hj (by simp), fun w j hj => absurd hj (by simp)⟩⟩
  | succ p ih =>
    intro hF hK hA
    obtain ⟨F⟩ := ih (fun i hi => hF i (by lia)) (fun i hi j hj => hK i (by lia) j (by lia))
      fun i hi j hj => hA i (by lia) j (by lia)
    obtain ⟨G⟩ := hF p (by lia)
    have h1 : Disjoint ((Finset.range p).biUnion K) (K p) :=
      (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi => by
        have := Finset.mem_range.mp hi
        exact hK i (by lia) p (by lia) (by lia)
    have h2 : Disjoint ((Finset.range p).biUnion A) (A p) :=
      (Finset.disjoint_biUnion_left _ _ _).mpr fun i hi => by
        have := Finset.mem_range.mp hi
        exact hA i (by lia) p (by lia) (by lia)
    have H := F.union G h1 h2
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_comm,
      Finset.union_comm (A p), Nat.succ_mul]
    exact ⟨H⟩

/-- **Reduction to the jumps of small order.** Let `n = q m` be odd, and let `L` be a set of jumps
such that `C_m(L)`, connected or not, admits an ecd with `|L| + 1` classes. Let `a i, b i`, `i < p`,
be further jumps such that none of `a i`, `b i`, `a i + b i`, `a i - b i` lies in the subgroup of
order `m`, and such that every pair generates a subgroup of order at least `32 p m ^ 2`. Then
`C_n(q L ∪ {a 0, b 0, …})` has ecd index `|L| + 2 p + 1`.

**小さい位数のジャンプへの帰着。** `n = q m` を奇数とし、`C_m(L)`（連結でなくてもよい）が、`|L| + 1`
個の類による偶サイクル分解を持つとする。残りのジャンプは `p` 個の対 `a i, b i` に分かれ、`a i`、
`b i`、`a i + b i`、`a i - b i` のどれも位数 `m` の部分群に入らず、どの対も位数が `32 p m ^ 2`
以上の部分群を生成するとする。このとき、`C_n(q L ∪ {a 0, b 0, …})` の ecd 指数は `|L| + 2 p + 1`
である。 -/
theorem ecdIndexEq_of_large_pairs_over {n q m p : ℕ} (hn : n = q * m) (hp : 0 < p)
    {L : Finset ℕ} (hL : HasKEcd (C m L) (L.card + 1)) (a b : ℕ → ℕ)
    (hab : ∀ i < p, a i ≠ b i)
    (hdis : ∀ i < p, ∀ j < p, i ≠ j → Disjoint ({a i, b i} : Finset ℕ) {a j, b j})
    (hdL : Disjoint (L.image (q * ·)) ((Finset.range p).biUnion fun i => {a i, b i}))
    (hJ : GoodJumps n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}))
    (qa : ∀ i < p, ¬ q ∣ a i) (qb : ∀ i < p, ¬ q ∣ b i) (qs : ∀ i < p, ¬ q ∣ a i + b i)
    (qd : ∀ i < p, ¬ a i ≡ b i [MOD q])
    (hbig : ∀ i < p, 32 * p * m ^ 2 * Nat.gcd (Nat.gcd n (a i)) (b i) ≤ n) :
    EcdIndexEq (C n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}))
      (L.card + 2 * p + 1) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have : NeZero m := ⟨hm.ne'⟩
  have hmJ : ∀ i < p, ∀ x ∈ ({a i, b i} : Finset ℕ), 0 < x ∧ 2 * x < n := fun i hi x hx => by
    have : x ∈ L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i} :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩)
    exact ⟨hJ.pos _ this, hJ.lt _ this⟩
  have pa : ∀ i < p, 0 < a i ∧ 2 * a i < n := fun i hi => hmJ i hi _ (by simp)
  have pb : ∀ i < p, 0 < b i ∧ 2 * b i < n := fun i hi => hmJ i hi _ (by simp)
  -- the block in the small subgroup
  have hLg : GoodJumps m L := by
    refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := hJ.odd; rw [hn] at this; exact (Nat.odd_mul.mp this).2
    · have := hJ.pos (q * j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
      exact Nat.pos_of_mul_pos_left this
    · have := hJ.lt (q * j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
      rw [hn, show 2 * (q * j) = q * (2 * j) by ring] at this
      exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨S, ⟨x, hx⟩, ⟨F⟩⟩ := exists_blockColouring_of_hasKEcd hLg hL
  have hSm : S.card < m := by
    have hS : S ≠ Finset.univ := fun h => hx (by rw [h]; exact Finset.mem_univ x)
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
    rwa [Finset.card_univ, ZMod.card] at this
  -- the 4-cycles of the pairs
  let h : ℕ → ℕ := fun i => Nat.gcd (Nat.gcd n (a i)) (b i)
  obtain ⟨t, ht⟩ := exists_thin_positions hq hm a b h
    (fun i _ => hn ▸ (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    (fun i _ => (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    (fun i _ => Nat.gcd_dvd_right _ _) (fun i hi => by
      refine Nat.le_of_mul_le_mul_right ?_ hm
      rw [← hn]
      refine le_trans (le_of_eq ?_) (hbig i hi)
      simp only [h]; ring)
  let Q : ℕ → Finset ℕ := fun i => (Finset.range (h i)).biUnion fun u =>
    sqAt n (u + h i * t i u) (a i) (b i)
  let A : ℕ → Finset (ZMod n) := fun i => Finset.univ.filter fun w : ZMod n => w.val ∈ Q i
  have hqn : q ∣ n := ⟨m, hn⟩
  -- every vertex of `A i`, in the form of `exists_thin_positions`
  have hform : ∀ i, ∀ w ∈ A i, ∃ u < h i, ∃ x ∈ sqPts (a i) (b i),
      w.val = (u + h i * t i u + x) % n := by
    intro i w hw
    obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hw).2
    refine ⟨u, Finset.mem_range.mp hu, ?_⟩
    simp only [sqAt, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    exacts [⟨0, by simp [sqPts], hw⟩, ⟨a i, by simp [sqPts], hw⟩,
      ⟨a i + b i, by simp [sqPts], hw⟩, ⟨b i, by simp [sqPts], hw⟩]
  have hone : ∀ i < p, ∀ j < p, ∀ w ∈ A i, ∀ w' ∈ A j, w.val % q = w'.val % q →
      i = j ∧ w = w' := by
    intro i hi j hj w hw w' hw' he
    obtain ⟨u, hu, x, hx, e⟩ := hform i w hw
    obtain ⟨u', hu', x', hx', e'⟩ := hform j w' hw'
    rw [e, e', Nat.mod_mod_of_dvd _ hqn, Nat.mod_mod_of_dvd _ hqn] at he
    obtain ⟨rfl, rfl, hxx⟩ := ht i hi j hj u hu u' hu' x hx x' hx' he
    obtain rfl := sqPts_inj (qa i hi) (qb i hi) (qs i hi) (qd i hi) x hx x' hx' hxx
    exact ⟨rfl, ZMod.val_injective n (e.trans e'.symm)⟩
  have hAd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (A i) (A j) := fun i hi j hj hij =>
    Finset.disjoint_left.mpr fun w hw hw' => hij (hone i hi j hj w hw w hw' rfl).1
  obtain ⟨G⟩ := exists_blockColouring_biUnion (n := n) (c := 2) (fun i => {a i, b i}) A p
    (fun i hi => exists_placed_pair hno (hab i hi) (pa i hi).1 (pa i hi).2 (pb i hi).1
      (pb i hi).2 (by
        have h1 := hbig i hi
        have h2 : 0 < Nat.gcd (Nat.gcd n (a i)) (b i) := Nat.gcd_pos_of_pos_right _ (pb i hi).1
        refine (Nat.le_div_iff_mul_le h2).mpr (le_trans (Nat.mul_le_mul_right _ ?_) h1)
        have : 1 ≤ p * m ^ 2 := Nat.mul_pos hp (pow_pos hm 2)
        calc 7 ≤ 32 * 1 := by norm_num
          _ ≤ 32 * (p * m ^ 2) := Nat.mul_le_mul_left _ this
          _ = _ := by ring) (t i)
      fun u hu x hx => Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, hx⟩) hdis hAd
  have hcard : ((Finset.range p).biUnion fun i => ({a i, b i} : Finset ℕ)).card = p * 2 := by
    rw [Finset.card_biUnion fun i hi j hj hij =>
        hdis i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij,
      Finset.sum_congr rfl fun i hi => Finset.card_pair (hab i (Finset.mem_range.mp hi))]
    simp
  have := ecdIndexEq_of_block_and_sparse hn F G rfl hcard (fun r => by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_one.mpr ?_)) (by rwa [one_mul])
    intro w hw w' hw'
    obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw', hr'⟩ := Finset.mem_filter.mp hw'
    obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨j, hj, hw'⟩ := Finset.mem_biUnion.mp hw'
    exact (hone i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) w hw w' hw'
      (hr.trans hr'.symm)).2) hdL hJ
    ⟨a 0, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hp, by simp⟩)⟩
  rwa [mul_comm p 2] at this

end EcdCirculants
