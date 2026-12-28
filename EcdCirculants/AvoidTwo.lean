import EcdCirculants.Reduction

/-!
# Colourings whose last class avoids two given vertices

`AvoidsTwo n J`: for any two vertices of `C_n(J)` there is a local colouring with `|J|` classes and
a last class that misses both.  This property is passed on from a small subgroup to `ZMod n`
(`avoidsTwo_of_large_pairs_over`): if the jumps in the subgroup of order `m` have it, and the other
jumps split into `p` pairs that generate subgroups of order at least `32 p m`, then the set of all
jumps has it.
-/

namespace EcdCirculants

/-- For any two vertices there is a colouring whose last class misses both. -/
def AvoidsTwo (n : ℕ) (J : Finset ℕ) : Prop :=
  ∀ x y : ZMod n, ∃ S : Finset (ZMod n), x ∉ S ∧ y ∉ S ∧ Nonempty (BlockColouring n J J.card S)

/-- The empty block. -/
lemma nonempty_blockColouring_empty (n : ℕ) : Nonempty (BlockColouring n ∅ 0 ∅) :=
  ⟨⟨fun _ _ => (none, false), fun w j hj => absurd hj (by simp),
    fun w j hj => absurd hj (by simp), fun w j hj => absurd hj (by simp)⟩⟩

lemma avoidsTwo_empty (n : ℕ) : AvoidsTwo n ∅ := fun _ _ =>
  ⟨∅, by simp, by simp, nonempty_blockColouring_empty n⟩

theorem AvoidsTwo.ecdIndexEq {n : ℕ} [NeZero n] {J : Finset ℕ} (h : AvoidsTwo n J)
    (hJ : GoodJumps n J) (hne : J.Nonempty) : EcdIndexEq (C n J) (J.card + 1) := by
  obtain ⟨S, -, -, ⟨F⟩⟩ := h 0 0
  obtain ⟨G⟩ := nonempty_blockColouring_empty n
  have := ecdIndexEq_of_two_blocks F G rfl rfl (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _) (by rwa [Finset.union_empty]) (by rwa [Finset.union_empty])
  rwa [Finset.union_empty] at this

/-- Translation of a block colouring. -/
def BlockColouring.translate {n c : ℕ} {J : Finset ℕ} {S : Finset (ZMod n)}
    (F : BlockColouring n J c S) (s : ZMod n) :
    BlockColouring n J c (S.map (Equiv.addRight s).toEmbedding) := by
  have key : ∀ w j σ, hc (fun j w => F.f j (w - s)) w j σ = hc F.f (w - s) j σ := by
    intro w j σ
    cases σ
    · simp only [hc, Bool.false_eq_true, if_false]; rw [sub_right_comm]
    · simp only [hc, if_true]
  refine ⟨fun j w => F.f j (w - s), fun w j hj σ => ?_, fun w j hj j' hj' σ σ' hne hcl => ?_,
    fun w j hj σ hn => ?_⟩
  · simp only [key]; exact F.partner (w - s) j hj σ
  · simp only [key] at hcl ⊢; exact F.distinct (w - s) j hj j' hj' σ σ' hne hcl
  · rw [key] at hn
    exact Finset.mem_map.mpr ⟨w - s, F.support (w - s) j hj σ hn, by simp⟩

/-- A different block colouring of `C_m(K)` in every coset. -/
theorem exists_placed_family {n g m c : ℕ} [NeZero n] (h : n = g * m) {K : Finset ℕ}
    (S : ℕ → Finset (ZMod m)) (F : ∀ i, BlockColouring m K c (S i)) :
    Nonempty (BlockColouring n (K.image (g * ·)) c
      (Finset.univ.filter fun w : ZMod n => ((w.val / g : ℕ) : ZMod m) ∈ S (w.val % g))) := by
  classical
  subst h
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => NeZero.ne (g * m) (by simp [h0])
  let G : ℕ → ℕ → ZMod m → Option (Fin c) × Bool := fun i j z => (F i).f j z
  have key : ∀ (w : ZMod (g * m)) (k : ℕ) (σ : Bool),
      hc (fun j w => G (liftIdx g m w) (j / g) (liftPos g m w)) w (g * k) σ =
        hc (F (liftIdx g m w)).f (liftPos g m w) k σ := fun w k σ => hc_lift hg G w k σ
  refine ⟨⟨fun j w => G (liftIdx g m w) (j / g) (liftPos g m w), ?_, ?_, ?_⟩⟩
  · intro w j hj σ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k', hk', σ', hne, hcl⟩ := (F (liftIdx g m w)).partner (liftPos g m w) k hk σ
    refine ⟨g * k', Finset.mem_image_of_mem _ hk', σ', fun he => hne ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg h1) h2
    · simp only [key]; exact hcl
  · intro w j hj j' hj' σ σ' hne hcl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hj'
    simp only [key] at hcl ⊢
    refine (F (liftIdx g m w)).distinct _ k hk k' hk' σ σ' (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1, h2]
  · intro w j hj σ h2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [key] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F (liftIdx g m w)).support _ k hk σ h2⟩

/-- If `q` does not divide both `a` and `b`, at most two of `0, a, a + b, b` lie in a given residue
class modulo `q`. -/
lemma sqPts_two {q a b : ℕ} (h : ¬ (q ∣ a ∧ q ∣ b)) (c : ℕ) :
    ∃ y z, ∀ x ∈ sqPts a b, x ≡ c [MOD q] → x = y ∨ x = z := by
  have c1 : ∀ x y, x + y ≡ c [MOD q] → x ≡ c [MOD q] → q ∣ y := fun x y h1 h2 =>
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' x (h1.trans h2.symm))
  have c0 : ∀ y, y ≡ c [MOD q] → 0 ≡ c [MOD q] → q ∣ y := fun y h1 h2 =>
    Nat.modEq_zero_iff_dvd.mp (h1.trans h2.symm)
  have c2 : ∀ x y, x + y ≡ c [MOD q] → y ≡ c [MOD q] → q ∣ x := fun x y h1 h2 =>
    c1 y x (by rwa [add_comm]) h2
  by_cases ha : q ∣ a
  · have hb : ¬ q ∣ b := fun hb => h ⟨ha, hb⟩
    refine ⟨if 0 ≡ c [MOD q] then 0 else b, if a ≡ c [MOD q] then a else a + b, fun x hx hc => ?_⟩
    simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [hc]
    · simp [hc]
    · right; rw [if_neg fun h1 => hb (c1 _ _ hc h1)]
    · left; rw [if_neg fun h1 => hb (c0 _ hc h1)]
  · refine ⟨if 0 ≡ c [MOD q] then 0 else a, if b ≡ c [MOD q] then b else a + b, fun x hx hc => ?_⟩
    simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [hc]
    · left; rw [if_neg fun h1 => ha (c0 _ hc h1)]
    · right; rw [if_neg fun h1 => ha (c2 _ _ hc h1)]
    · simp [hc]

/-- **Merging a block in a small subgroup with sparse blocks.** Let `n = q m`, let `C_m(L)` have the
property `AvoidsTwo`, and let the other jumps `K₂` have a colouring on `ZMod n` whose last class lies
in `AA`. If every residue class modulo `q` contains at most two vertices of `AA`, and `AA` meets fewer
than `q / 2` residue classes, then the set of all jumps has the property `AvoidsTwo`.

**小さい部分群に入る組と、まばらな組の合併。** `n = q m` とし、`C_m(L)` が性質 `AvoidsTwo` を持つと
する。残りのジャンプ `K₂` には、最後の類が `AA` に収まる `ZMod n` 上の彩色があるとする。`q` を法とする
どの剰余類にも `AA` の頂点が2つ以下しかなく、`AA` と交わる剰余類の数が `q / 2` より小さいなら、
ジャンプ全体が性質 `AvoidsTwo` を持つ。 -/
theorem avoidsTwo_of_sparse {n q m : ℕ} [NeZero n] [NeZero m] (hn : n = q * m)
    {L K₂ : Finset ℕ} {AA : Finset (ZMod n)} (hL : AvoidsTwo m L)
    (G : BlockColouring n K₂ K₂.card AA) (hdL : Disjoint (L.image (q * ·)) K₂)
    (htwo : ∀ r, ∃ y z : ZMod n, ∀ w ∈ AA, w.val % q = r → w = y ∨ w = z)
    (H : Finset (ZMod q)) (hH : ∀ w ∈ AA, ((w.val : ℕ) : ZMod q) ∈ H) (hHc : 2 * H.card < q) :
    AvoidsTwo n (L.image (q * ·) ∪ K₂) := by
  classical
  intro x₀ y₀
  have hq : 0 < q := by lia
  have : NeZero q := ⟨hq.ne'⟩
  have hqn : q ∣ n := ⟨m, hn⟩
  let φ := ZMod.castHom hqn (ZMod q)
  have hφ : ∀ w : ZMod n, φ w = ((w.val % q : ℕ) : ZMod q) := fun w => by
    rw [ZMod.natCast_mod]
    conv_lhs => rw [← ZMod.natCast_zmod_val w]
    exact map_natCast φ _
  obtain ⟨σ, hσ⟩ := exists_free
    ((H.image fun w => φ x₀ - w) ∪ H.image fun w => φ y₀ - w) (by
      refine lt_of_le_of_lt ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) ?_
      lia)
  let s : ZMod n := ((σ.val : ℕ) : ZMod n)
  have hs : φ s = σ := by simp only [s, map_natCast, ZMod.natCast_zmod_val]
  have hx₁ : ∀ w ∈ AA, w.val % q ≠ (x₀ - s).val % q := fun w hw he => hσ <| by
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hH w hw, ?_⟩)
    have : ((w.val : ℕ) : ZMod q) = φ (x₀ - s) := by rw [hφ, ← he, ZMod.natCast_mod]
    rw [this, map_sub, hs]; ring
  have hy₁ : ∀ w ∈ AA, w.val % q ≠ (y₀ - s).val % q := fun w hw he => hσ <| by
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hH w hw, ?_⟩)
    have : ((w.val : ℕ) : ZMod q) = φ (y₀ - s) := by rw [hφ, ← he, ZMod.natCast_mod]
    rw [this, map_sub, hs]; ring
  -- the colouring of the small block in every coset
  have hfam : ∀ r, ∃ S : Finset (ZMod m), Nonempty (BlockColouring m L L.card S) ∧
      ∀ w : ZMod n, (w ∈ AA ∨ w = x₀ - s ∨ w = y₀ - s) → w.val % q = r →
        ((w.val / q : ℕ) : ZMod m) ∉ S := by
    intro r
    suffices HH : ∃ y z : ZMod n, ∀ w : ZMod n, (w ∈ AA ∨ w = x₀ - s ∨ w = y₀ - s) →
        w.val % q = r → w = y ∨ w = z by
      obtain ⟨y, z, hyz⟩ := HH
      obtain ⟨S, h1, h2, h3⟩ := hL ((y.val / q : ℕ) : ZMod m) ((z.val / q : ℕ) : ZMod m)
      refine ⟨S, h3, fun w hw hr => ?_⟩
      rcases hyz w hw hr with rfl | rfl
      · exact h1
      · exact h2
    by_cases hr : (x₀ - s).val % q = r ∨ (y₀ - s).val % q = r
    · refine ⟨x₀ - s, y₀ - s, fun w hw hwr => ?_⟩
      rcases hw with hw | hw
      · rcases hr with hr | hr
        · exact absurd (hwr.trans hr.symm) (hx₁ w hw)
        · exact absurd (hwr.trans hr.symm) (hy₁ w hw)
      · exact hw
    · obtain ⟨y, z, hyz⟩ := htwo r
      refine ⟨y, z, fun w hw hwr => ?_⟩
      rcases hw with hw | rfl | rfl
      · exact hyz w hw hwr
      · exact absurd (Or.inl hwr) hr
      · exact absurd (Or.inr hwr) hr
  choose S hF hSav using hfam
  obtain ⟨F⟩ := exists_placed_family hn S fun r => (hF r).some
  have hc1 : (L.image (q * ·)).card = L.card :=
    Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hq h
  have hU := (F.union G hdL (Finset.disjoint_left.mpr fun w hw hwA =>
    hSav _ w (Or.inl hwA) rfl (Finset.mem_filter.mp hw).2)).translate s
  have hnot : ∀ z : ZMod n, (∀ w ∈ AA, w.val % q ≠ (z - s).val % q) →
      (z - s = x₀ - s ∨ z - s = y₀ - s) →
      z ∉ ((Finset.univ.filter fun w : ZMod n => ((w.val / q : ℕ) : ZMod m) ∈ S (w.val % q)) ∪
        AA).map (Equiv.addRight s).toEmbedding := by
    intro z hz hz' hmem
    obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hmem
    have hw' : w = z - s := by
      rw [← hwz]; simp
    subst hw'
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hSav _ (z - s) (Or.inr hz') rfl (Finset.mem_filter.mp hw).2
    · exact hz _ hw rfl
  refine ⟨_, hnot x₀ hx₁ (Or.inl rfl), hnot y₀ hy₁ (Or.inr rfl), ?_⟩
  rw [Finset.card_union_of_disjoint hdL, hc1]
  exact ⟨hU⟩

/-- **Merging a block in a small subgroup with pairs in thin position.** Let `n = q m` be odd, let
`C_m(L)` have the property `AvoidsTwo`, and let the other jumps split into `p` pairs of indices
`gcd(n, a i, b i)` with orders at least 7. If the 4-cycles of the pairs can be placed at positions `t`
such that different 4-cycles never meet a common residue class modulo `q`, and if they meet fewer than
`q / 2` classes, the set of all jumps has the property `AvoidsTwo`. -/
theorem avoidsTwo_of_thin_pairs {n q m p : ℕ} (hn : n = q * m)
    {L : Finset ℕ} (hL : AvoidsTwo m L) (a b : ℕ → ℕ)
    (hab : ∀ i < p, a i ≠ b i)
    (hdis : ∀ i < p, ∀ j < p, i ≠ j → Disjoint ({a i, b i} : Finset ℕ) {a j, b j})
    (hdL : Disjoint (L.image (q * ·)) ((Finset.range p).biUnion fun i => {a i, b i}))
    (hJ : GoodJumps n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}))
    (h7 : ∀ i < p, 7 ≤ n / Nat.gcd (Nat.gcd n (a i)) (b i))
    (hsize : 8 * ∑ i ∈ Finset.range p, Nat.gcd (Nat.gcd n (a i)) (b i) < q) (t : ℕ → ℕ → ℕ)
    (ht : ∀ i < p, ∀ i' < p, ∀ u < Nat.gcd (Nat.gcd n (a i)) (b i),
      ∀ u' < Nat.gcd (Nat.gcd n (a i')) (b i'), ∀ x ∈ sqPts (a i) (b i),
        ∀ x' ∈ sqPts (a i') (b i'), u + Nat.gcd (Nat.gcd n (a i)) (b i) * t i u + x ≡
          u' + Nat.gcd (Nat.gcd n (a i')) (b i') * t i' u' + x' [MOD q] →
            i = i' ∧ u = u' ∧ x ≡ x' [MOD q]) :
    AvoidsTwo n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}) := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne n (by simp [hn, h])
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hqn : q ∣ n := ⟨m, hn⟩
  have hmJ : ∀ i < p, ∀ x ∈ ({a i, b i} : Finset ℕ), 0 < x ∧ 2 * x < n := fun i hi x hx => by
    have : x ∈ L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i} :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hx⟩)
    exact ⟨hJ.pos _ this, hJ.lt _ this⟩
  have pa : ∀ i < p, 0 < a i ∧ 2 * a i < n := fun i hi => hmJ i hi _ (by simp)
  have pb : ∀ i < p, 0 < b i ∧ 2 * b i < n := fun i hi => hmJ i hi _ (by simp)
  let h : ℕ → ℕ := fun i => Nat.gcd (Nat.gcd n (a i)) (b i)
  -- a pair does not lie in the small subgroup
  have hnd : ∀ i < p, ¬ (q ∣ a i ∧ q ∣ b i) := fun i hi hd => by
    have h1 : q ∣ h i := Nat.dvd_gcd (Nat.dvd_gcd hqn hd.1) hd.2
    have h2 : 0 < h i := Nat.gcd_pos_of_pos_right _ (pb i hi).1
    have h3 := Nat.le_of_dvd h2 h1
    have h4 : h i ≤ ∑ i ∈ Finset.range p, h i :=
      Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    have h5 : 8 * ∑ i ∈ Finset.range p, h i < q := hsize
    lia
  let Q : ℕ → Finset ℕ := fun i => (Finset.range (h i)).biUnion fun u =>
    sqAt n (u + h i * t i u) (a i) (b i)
  let A : ℕ → Finset (ZMod n) := fun i => Finset.univ.filter fun w : ZMod n => w.val ∈ Q i
  let AA : Finset (ZMod n) := (Finset.range p).biUnion A
  have hform : ∀ i, ∀ w ∈ A i, ∃ u < h i, ∃ x ∈ sqPts (a i) (b i),
      w.val = (u + h i * t i u + x) % n := by
    intro i w hw
    obtain ⟨u, hu, hw⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hw).2
    refine ⟨u, Finset.mem_range.mp hu, ?_⟩
    simp only [sqAt, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    exacts [⟨0, by simp [sqPts], hw⟩, ⟨a i, by simp [sqPts], hw⟩,
      ⟨a i + b i, by simp [sqPts], hw⟩, ⟨b i, by simp [sqPts], hw⟩]
  have hAd : ∀ i < p, ∀ j < p, i ≠ j → Disjoint (A i) (A j) := fun i hi j hj hij =>
    Finset.disjoint_left.mpr fun w hw hw' => by
      obtain ⟨u, hu, x, hx, e⟩ := hform i w hw
      obtain ⟨u', hu', x', hx', e'⟩ := hform j w hw'
      have he : (u + h i * t i u + x) % q = (u' + h j * t j u' + x') % q := by
        rw [← Nat.mod_mod_of_dvd _ hqn, ← e, e', Nat.mod_mod_of_dvd _ hqn]
      exact hij (ht i hi j hj u hu u' hu' x hx x' hx' he).1
  -- at most two vertices in every residue class
  have htwo : ∀ r, ∃ y z : ZMod n, ∀ w ∈ AA, w.val % q = r → w = y ∨ w = z := by
    intro r
    by_cases hex : ∃ w ∈ AA, w.val % q = r
    · obtain ⟨w₀, hw₀, hr₀⟩ := hex
      obtain ⟨i, hi, hw₀⟩ := Finset.mem_biUnion.mp hw₀
      have hi := Finset.mem_range.mp hi
      obtain ⟨u, hu, x₁, hx₁, e₁⟩ := hform i w₀ hw₀
      obtain ⟨y, z, hyz⟩ := sqPts_two (hnd i hi) x₁
      refine ⟨((u + h i * t i u + y : ℕ) : ZMod n), ((u + h i * t i u + z : ℕ) : ZMod n),
        fun w hw hr => ?_⟩
      obtain ⟨j, hj, hw⟩ := Finset.mem_biUnion.mp hw
      have hj := Finset.mem_range.mp hj
      obtain ⟨u', hu', x', hx', e'⟩ := hform j w hw
      have he : (u' + h j * t j u' + x') % q = (u + h i * t i u + x₁) % q := by
        rw [← Nat.mod_mod_of_dvd _ hqn, ← e', hr, ← hr₀, e₁, Nat.mod_mod_of_dvd _ hqn]
      obtain ⟨rfl, rfl, hxx⟩ := ht j hj i hi u' hu' u hu x' hx' x₁ hx₁ he
      have hw' : w = ((u' + h j * t j u' + x' : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_zmod_val w, e', ZMod.natCast_mod]
      rcases hyz x' hx' hxx with rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
    · exact ⟨0, 0, fun w hw hr => absurd ⟨w, hw, hr⟩ hex⟩
  -- the 4-cycles meet few residue classes
  have hAcard : 2 * AA.card < q := by
    have h1 : ∀ i ∈ Finset.range p, (A i).card ≤ h i * 4 := by
      intro i hi
      refine (Finset.card_le_card_of_injOn ZMod.val (t := Q i)
        (fun w hw => (Finset.mem_filter.mp hw).2)
        fun x _ y _ hxy => ZMod.val_injective n hxy).trans ?_
      have := Finset.card_biUnion_le_card_mul (Finset.range (h i))
        (fun u => sqAt n (u + h i * t i u) (a i) (b i)) 4 fun _ _ => Finset.card_le_four
      simpa using this
    have h2 : AA.card ≤ (∑ i ∈ Finset.range p, h i) * 4 := by
      rw [Finset.sum_mul]; exact Finset.card_biUnion_le.trans (Finset.sum_le_sum h1)
    have h3 : 8 * ∑ i ∈ Finset.range p, h i < q := hsize
    lia
  obtain ⟨G⟩ := exists_blockColouring_biUnion (n := n) (c := 2) (fun i => {a i, b i}) A p
    (fun i hi => exists_placed_pair hno (hab i hi) (pa i hi).1 (pa i hi).2 (pb i hi).1
      (pb i hi).2 (h7 i hi) (t i)
      fun u hu x hx => Finset.mem_biUnion.mpr ⟨u, Finset.mem_range.mpr hu, hx⟩) hdis hAd
  have hcard : ((Finset.range p).biUnion fun i => ({a i, b i} : Finset ℕ)).card = p * 2 := by
    rw [Finset.card_biUnion fun i hi j hj hij =>
        hdis i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij,
      Finset.sum_congr rfl fun i hi => Finset.card_pair (hab i (Finset.mem_range.mp hi))]
    simp
  rw [← hcard] at G
  exact avoidsTwo_of_sparse hn hL G hdL htwo (AA.image fun w => ((w.val : ℕ) : ZMod q))
    (fun w hw => Finset.mem_image_of_mem _ hw)
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 Finset.card_image_le) hAcard)

/-- **Passing on `AvoidsTwo` from a small subgroup.** Let `n = q m` be odd, let `C_m(L)` have the
property `AvoidsTwo` (`L` may be empty), and let the other jumps split into `p` pairs, each of which
generates a subgroup of order at least `32 p m`. Then the set of all jumps has the property.

**小さい部分群からの受け渡し。** `n = q m` を奇数とし、`C_m(L)` では、どの2頂点についても、それらを
通らない最後の類を持つ彩色があるとする（`L` は空でもよい）。残りのジャンプは `p` 個の対に分かれ、
どの対も位数が `32 p m` 以上の部分群を生成するとする。このとき、ジャンプ全体も同じ性質を持つ。 -/
theorem avoidsTwo_of_large_pairs_over {n q m p : ℕ} (hn : n = q * m) (hp : 0 < p)
    {L : Finset ℕ} (hL : AvoidsTwo m L) (a b : ℕ → ℕ)
    (hab : ∀ i < p, a i ≠ b i)
    (hdis : ∀ i < p, ∀ j < p, i ≠ j → Disjoint ({a i, b i} : Finset ℕ) {a j, b j})
    (hdL : Disjoint (L.image (q * ·)) ((Finset.range p).biUnion fun i => {a i, b i}))
    (hJ : GoodJumps n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}))
    (hbig : ∀ i < p, 32 * p * m * Nat.gcd (Nat.gcd n (a i)) (b i) ≤ n) :
    AvoidsTwo n (L.image (q * ·) ∪ (Finset.range p).biUnion fun i => {a i, b i}) := by
  have hn0 : 0 < n := hJ.odd.pos
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => hn0.ne' (by simp [hn, h])
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hn0.ne' (by simp [hn, h])
  let h : ℕ → ℕ := fun i => Nat.gcd (Nat.gcd n (a i)) (b i)
  have hbig' : ∀ i < p, 32 * p * h i ≤ q := fun i hi => by
    refine Nat.le_of_mul_le_mul_right ?_ hm
    rw [← hn]
    refine le_trans (le_of_eq ?_) (hbig i hi)
    simp only [h]; ring
  obtain ⟨t, ht⟩ := exists_thin_positions hq a b h
    (fun i _ => (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    (fun i _ => Nat.gcd_dvd_right _ _) hbig'
  refine avoidsTwo_of_thin_pairs hn hL a b hab hdis hdL hJ (fun i hi => ?_) ?_ t ht
  · have h2 : 0 < Nat.gcd (Nat.gcd n (a i)) (b i) :=
      Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hn0)
    refine (Nat.le_div_iff_mul_le h2).mpr (le_trans (Nat.mul_le_mul_right _ ?_) (hbig i hi))
    have : 1 ≤ p * m := Nat.mul_pos hp hm
    calc 7 ≤ 32 * 1 := by norm_num
      _ ≤ 32 * (p * m) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  · have h1 : p * (32 * ∑ i ∈ Finset.range p, h i) ≤ p * q := by
      have := Finset.sum_le_card_nsmul (Finset.range p) (fun i => 32 * p * h i) q
        fun i hi => hbig' i (Finset.mem_range.mp hi)
      rw [← Finset.mul_sum, Finset.card_range, smul_eq_mul] at this
      exact le_trans (le_of_eq (by ring)) this
    have h2 := Nat.le_of_mul_le_mul_left h1 hp
    change 8 * ∑ i ∈ Finset.range p, h i < q
    lia

end EcdCirculants
