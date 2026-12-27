import EcdCirculants.AvoidTwo
import EcdCirculants.StrongOne

/-!
# Pairs of large order: a colouring with a small last class

The counting argument of `BlockMainB.lean` for pairs, with the size of the last class: one 4-cycle in
every coset of every pair (`exists_pairs_colouring`).  If fewer than half of the vertices are used,
the last class can be translated away from any two vertices.
-/

namespace EcdCirculants

/-- **Pairs, with the size of the last class.** The pairs `a i, b i`, `i ≤ q`, have indices
`h i = gcd(n, a i, b i)`; `h q` is the largest, `16 q < n / h q`, `16 < n / h i`, and
`16 ∑_{j<i} (h i + h j) ≤ n` for `i < q`. Then all pairs together have a colouring whose last class has
at most `4 ∑ h i` vertices. -/
theorem exists_pairs_colouring {n q : ℕ} [NeZero n] (hno : n % 2 = 1) (a b h : ℕ → ℕ)
    (hh : ∀ i, h i = Nat.gcd (Nat.gcd n (a i)) (b i))
    (hab : ∀ i, a i ≠ b i) (ha : ∀ i, 0 < a i ∧ 2 * a i < n) (hb : ∀ i, 0 < b i ∧ 2 * b i < n)
    (hdis : ∀ i < q + 1, ∀ j < q + 1, i ≠ j → Disjoint ({a i, b i} : Finset ℕ) {a j, b j})
    (hmax : ∀ i, h i ≤ h q) (h16 : ∀ i, 16 < n / h i) (h0 : 16 * q < n / h q)
    (h1 : ∀ i < q, 16 * ∑ j ∈ Finset.range i, (h i + h j) ≤ n) :
    ∃ S : Finset (ZMod n), S.card ≤ ∑ i ∈ Finset.range (q + 1), h i * 4 ∧
      Nonempty (BlockColouring n ((Finset.range (q + 1)).biUnion fun i => {a i, b i})
        ((q + 1) * 2) S) := by
  classical
  choose g m a₁ b₁ hg hn _ ea eb _ S hS F using fun i => exists_component hno (hab i)
    (ha i).1 (ha i).2 (hb i).1 (hb i).2 (by rw [← hh i]; exact h16 i)
  have hgh : ∀ i, g i = h i := fun i => (hg i).trans (hh i).symm
  have hg0 : ∀ i, 0 < g i := fun i =>
    Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn i, h])
  have hm : ∀ i, NeZero (m i) := fun i => ⟨fun h => NeZero.ne n (by simp [hn i, h])⟩
  have hmq : ∀ i, n / h i = m i := fun i => by
    rw [← hgh i]; conv_lhs => rw [hn i]
    exact Nat.mul_div_cancel_left _ (hg0 i)
  obtain ⟨t, ht⟩ := exists_block_shifts' (n := n) g m S hn hg0 q
    (fun j _ => by rw [hgh, hgh]; exact hmax j)
    (by
      intro i hi
      have h2 := h1 i hi
      rw [Finset.mul_sum] at h2
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using Nat.pos_of_ne_zero (NeZero.ne n)
      refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty
        (Finset.nonempty_range_iff.mpr hi0.ne') fun j _ => ?_) h2
      rw [hgh, hgh]
      have h4 := Nat.mul_le_mul (hS j) (hS i)
      have h5 := hgh i ▸ hg0 i
      calc (S j).card * (S i).card * (h i + h j - 1)
          ≤ 16 * (h i + h j - 1) := Nat.mul_le_mul_right _ h4
        _ < 16 * (h i + h j) := by lia)
    (by
      have hsum : ∑ j ∈ Finset.range q, (S j).card ≤ q * 4 := by
        simpa using Finset.sum_le_card_nsmul (Finset.range q) (fun j => (S j).card) 4
          fun j _ => hS _
      have h4 := Nat.mul_le_mul hsum (hS q)
      rw [hmq] at h0
      lia)
  let A : ℕ → Finset (ZMod n) := fun i => Finset.univ.filter fun w : ZMod n =>
    ((w.val / g i : ℕ) : ZMod (m i)) - t i (w.val % g i) ∈ S i
  obtain ⟨G⟩ := exists_blockColouring_biUnion (n := n) (c := 2) (fun i => {a i, b i}) A (q + 1)
    (fun i _ => by
      obtain ⟨Fi⟩ := F i
      obtain ⟨Gi⟩ := Fi.toBlock.exists_placed (hn i) (t i)
      have himg : ({a₁ i, b₁ i} : Finset ℕ).image (g i * ·) = {a i, b i} := by
        rw [Finset.image_insert, Finset.image_singleton, ← ea i, ← eb i]
      rw [himg] at Gi
      exact ⟨Gi⟩) hdis
    (fun i hi j hj hij => by
      have key : ∀ i j, i < j → j < q + 1 → Disjoint (A i) (A j) := fun i j hij hj =>
        Finset.disjoint_left.mpr fun w hw hw' =>
          ht i j hij (by lia) w.val (ZMod.val_lt w) (Finset.mem_filter.mp hw).2
            (Finset.mem_filter.mp hw').2
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact key i j h hj
      · exact (key j i h hi).symm)
  refine ⟨_, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_), ⟨G⟩⟩
  refine (card_placed_le (hn i) (S i) (t i)).trans ?_
  rw [hgh]
  exact Nat.mul_le_mul_left _ (hS i)

/-- **Four jumps in two pairs of order greater than 16.** -/
theorem avoidsTwo_of_two_large_pairs {n a b c d : ℕ} (hJ : GoodJumps n ({a, b} ∪ {c, d}))
    (hab : a ≠ b) (hcd : c ≠ d) (hd : Disjoint ({a, b} : Finset ℕ) {c, d})
    (h1 : 16 < n / Nat.gcd (Nat.gcd n a) b) (h2 : 16 < n / Nat.gcd (Nat.gcd n c) d) :
    AvoidsTwo n ({a, b} ∪ {c, d}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  wlog hle : Nat.gcd (Nat.gcd n a) b ≤ Nat.gcd (Nat.gcd n c) d generalizing a b c d
  · have := this (a := c) (b := d) (c := a) (d := b) (by rwa [Finset.union_comm]) hcd hab hd.symm
      h2 h1 (le_of_not_ge hle)
    rwa [Finset.union_comm] at this
  have hp : ∀ x ∈ ({a, b} ∪ {c, d} : Finset ℕ), 0 < x ∧ 2 * x < n := fun x hx =>
    ⟨hJ.pos x hx, hJ.lt x hx⟩
  let u : ℕ → ℕ := fun i => if i = 0 then a else c
  let v : ℕ → ℕ := fun i => if i = 0 then b else d
  have hc2 : ∀ i, i = 0 ∨ i ≠ 0 := fun i => eq_or_ne i 0
  obtain ⟨S, hS, F⟩ := exists_pairs_colouring (n := n) (q := 1) hno u v
    (fun i => Nat.gcd (Nat.gcd n (u i)) (v i)) (fun _ => rfl)
    (fun i => by rcases hc2 i with h | h <;> simp [u, v, h, hab, hcd])
    (fun i => by rcases hc2 i with h | h <;> simp only [u, h, if_true, if_false] <;>
                  exact hp _ (by simp))
    (fun i => by rcases hc2 i with h | h <;> simp only [v, h, if_true, if_false] <;>
                  exact hp _ (by simp))
    (fun i hi j hj hij => by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by lia
      · simpa [u, v] using hd
      · simpa [u, v] using hd.symm)
    (fun i => by rcases hc2 i with h | h <;> simp [u, v, h, hle])
    (fun i => by rcases hc2 i with h | h <;> simp only [u, v, h, if_true, if_false] <;> assumption)
    (by simpa [u, v] using h2)
    (fun i hi => by obtain rfl : i = 0 := by lia
                    simp)
  have hU : (Finset.range (1 + 1)).biUnion (fun i => ({u i, v i} : Finset ℕ)) =
      {a, b} ∪ {c, d} := by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.range_one, Finset.singleton_biUnion,
      Finset.union_comm]
    simp [u, v]
  have hcard : ({a, b} ∪ {c, d} : Finset ℕ).card = (1 + 1) * 2 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair hab, Finset.card_pair hcd]
  rw [hU, ← hcard] at F
  obtain ⟨F⟩ := F
  refine avoidsTwo_of_card F ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hS
  simp only [u, v, if_true, one_ne_zero, if_false] at hS
  have k1 : 17 * Nat.gcd (Nat.gcd n a) b ≤ n :=
    (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self _ _)
  have k2 : 17 * Nat.gcd (Nat.gcd n c) d ≤ n :=
    (Nat.mul_le_mul_right _ h2).trans (Nat.div_mul_le_self _ _)
  lia

/-- **A block with a single 4-cycle and a pair of index `h`, with the property `AvoidsTwo`.** The
hypotheses are those of `ecdIndexEq_of_block_and_index_pair` and `8 (q + h) < n`. -/
theorem avoidsTwo_of_block_and_index_pair {n q m a b h : ℕ} (hn : n = q * m) (hq1 : 1 < q)
    (hm : 9 ≤ m) {L : Finset ℕ} {S : Finset (ZMod m)} (hS : S.card ≤ 4)
    (F : BlockColouring m L L.card S) (hab : a ≠ b) (hd : Disjoint (L.image (q * ·)) {a, b})
    (hJ : GoodJumps n (L.image (q * ·) ∪ {a, b})) (hh : h = Nat.gcd (Nat.gcd n a) b)
    (hc : Nat.Coprime h q)
    (hq : 3 * (h - 1) < q ∨ 2 * h < q ∧ (Nat.Coprime a q ∨ Nat.Coprime b q))
    (hsize : 8 * (q + h) < n) : AvoidsTwo n (L.image (q * ·) ∪ {a, b}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have : NeZero m := ⟨by lia⟩
  have ma : a ∈ L.image (q * ·) ∪ {a, b} := by simp
  have mb : b ∈ L.image (q * ·) ∪ {a, b} := by simp
  obtain ⟨A, hAc, hA2, ⟨G⟩⟩ := exists_index_pair_colouring hn hq1 hm hno hab
    ⟨hJ.pos _ ma, hJ.lt _ ma⟩ ⟨hJ.pos _ mb, hJ.lt _ mb⟩ hh hc hq
  let T : ℕ → Finset (ZMod m) := fun r =>
    (A.filter fun w => w.val % q = r).image fun w => ((w.val / q : ℕ) : ZMod m)
  have hT : ∀ r, (T r).card * S.card < m := fun r => by
    have h1 : (T r).card ≤ 2 := Finset.card_image_le.trans (hA2 r)
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 hS) (by lia)
  choose t ht using fun r => exists_translate_avoid (T r) S (hT r)
  obtain ⟨F'⟩ := F.exists_placed hn t
  have hc1 : (L.image (q * ·)).card = L.card :=
    Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left (by lia) h
  have H := F'.union G hd (by
    rw [Finset.disjoint_left]
    intro w hw hwA
    have hw := (Finset.mem_filter.mp hw).2
    refine ht (w.val % q) _ hw ?_
    rw [sub_add_cancel]
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwA, rfl⟩, rfl⟩)
  have hcard : (L.image (q * ·) ∪ {a, b}).card = L.card + 2 := by
    rw [Finset.card_union_of_disjoint hd, hc1, Finset.card_pair hab]
  rw [← hcard] at H
  refine avoidsTwo_of_card H ?_
  have h1 := Finset.card_union_le (Finset.univ.filter fun w : ZMod n =>
    ((w.val / q : ℕ) : ZMod m) - t (w.val % q) ∈ S) A
  have h2 := (card_placed_le hn S t).trans (Nat.mul_le_mul_left q hS)
  lia

/-! ### Two pairs, placed by first fit -/

/-- The 4-cycles of the pairs `a, b` and `c, d` can be placed by first fit, on fewer than `n / 2`
vertices. -/
def pack2OK (n a b c d : ℕ) : Bool :=
  ev a fun a => ev b fun b => ev c fun c => ev d fun d =>
  ev (Nat.gcd (Nat.gcd n a) b) fun h => ev (Nat.gcd (Nat.gcd n c) d) fun h' =>
    Nat.blt (8 * (h + h')) n && (Nat.ble 7 (n / h) && (Nat.ble 7 (n / h') &&
      match placeAll n 1 255 h a b (n / h) h 0 0 with
      | none => false
      | some st => (placeAll n 1 255 h' c d (n / h') h' st.1 st.2).isSome))

theorem avoidsTwo_of_pack2 {n a b c d : ℕ} (hJ : GoodJumps n ({a, b} ∪ {c, d}))
    (hab : a ≠ b) (hcd : c ≠ d) (hd : Disjoint ({a, b} : Finset ℕ) {c, d})
    (h : pack2OK n a b c d = true) : AvoidsTwo n ({a, b} ∪ {c, d}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hp : ∀ x ∈ ({a, b} ∪ {c, d} : Finset ℕ), 0 < x ∧ 2 * x < n := fun x hx =>
    ⟨hJ.pos x hx, hJ.lt x hx⟩
  have pa := hp a (by simp)
  have pb := hp b (by simp)
  have pc := hp c (by simp)
  have pd := hp d (by simp)
  unfold pack2OK at h
  simp only [ev_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 := Nat.blt_eq.mp h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  split at h4
  · exact absurd h4 (by simp)
  next st₁ hst₁ =>
  obtain ⟨st₂, hst₂⟩ := Option.isSome_iff_exists.mp h4
  obtain ⟨t₁, Q₁, hQ₁, -, hA₁⟩ := placeAll_spec (by norm_num) (accounts_zero 1 255) hst₁
  obtain ⟨t₂, Q₂, hQ₂, hd₂, -⟩ := placeAll_spec (by norm_num) hA₁ hst₂
  rw [Finset.union_empty] at hd₂
  let P : (ℕ → ℕ) → ℕ → ℕ → Finset ℕ := fun t a b =>
    (Finset.range (Nat.gcd (Nat.gcd n a) b)).biUnion fun u =>
      sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b
  have hP : ∀ t a b, (P t a b).card ≤ Nat.gcd (Nat.gcd n a) b * 4 := fun t a b => by
    have := Finset.card_biUnion_le_card_mul (Finset.range (Nat.gcd (Nat.gcd n a) b))
      (fun u => sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b) 4 fun _ _ => Finset.card_le_four
    simpa using this
  have hsub : ∀ {t a b} {Q : Finset ℕ}, (∀ u < Nat.gcd (Nat.gcd n a) b,
      ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ Q) → P t a b ⊆ Q := by
    intro t a b Q hQ x hx
    obtain ⟨u, hu, hx⟩ := Finset.mem_biUnion.mp hx
    exact hQ u (Finset.mem_range.mp hu) x hx
  have hin : ∀ t a b, ∀ u < Nat.gcd (Nat.gcd n a) b,
      ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ P t a b := fun t a b u hu x hx =>
    Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, hx⟩
  obtain ⟨F⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 h2 t₁ (hin t₁ a b)
  obtain ⟨G⟩ := exists_placed_pair hno hcd pc.1 pc.2 pd.1 pd.2 h3 t₂ (hin t₂ c d)
  have hdP : Disjoint (P t₁ a b) (P t₂ c d) :=
    Finset.disjoint_of_subset_left (hsub hQ₁) (Finset.disjoint_of_subset_right (hsub hQ₂) hd₂.symm)
  have H := F.union G hd (Finset.disjoint_filter.mpr fun w _ hw hw' =>
    Finset.disjoint_left.mp hdP hw hw')
  have hcard : ({a, b} ∪ {c, d} : Finset ℕ).card = 2 + 2 := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair hab, Finset.card_pair hcd]
  rw [← hcard] at H
  refine avoidsTwo_of_card H ?_
  have hc : ∀ Q : Finset ℕ, (Finset.univ.filter fun w : ZMod n => w.val ∈ Q).card ≤ Q.card :=
    fun Q => Finset.card_le_card_of_injOn ZMod.val (fun w hw => (Finset.mem_filter.mp hw).2)
      fun x _ y _ hxy => ZMod.val_injective n hxy
  have c1 := (hc _).trans (hP t₁ a b)
  have c2 := (hc _).trans (hP t₂ c d)
  have c3 := Finset.card_union_le (Finset.univ.filter fun w : ZMod n => w.val ∈ P t₁ a b)
    (Finset.univ.filter fun w : ZMod n => w.val ∈ P t₂ c d)
  lia

attribute [irreducible] pack2OK

end EcdCirculants
