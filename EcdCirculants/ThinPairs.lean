import EcdCirculants.VertexShifts
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# 4-cycles of several pairs that meet disjoint sets of residue classes

Each of the `p` pairs `a i, b i` needs a 4-cycle in every coset of the subgroup of index
`h i = gcd(n, a i, b i)`.  If `32 p h i ≤ q` for all `i`, the 4-cycles can be chosen such that
vertices of different 4-cycles are never congruent modulo `q` (`exists_thin_positions`).  For
`n = q m` this is a condition `32 p m ≤ n / h i` on the order of the subgroup of every pair.

Modulo `q`, the 4-cycles of pair `i` form `h i / d i` groups of four runs of length
`d i = gcd(h i, q)`.  The groups of all pairs are placed one after another by
`exists_block_shifts'`, the long runs first (`exists_antitone_enum`).  Two groups whose runs have
lengths at most `d` meet for fewer than `32 d` translations, so that the lengths of all groups,
which add up to `∑ h i`, decide whether there is room.
-/

namespace EcdCirculants

/-- An enumeration of a finite set by decreasing values of `f`. -/
lemma exists_antitone_enum {ι : Type} [Inhabited ι] (C : Finset ι) (f : ι → ℕ) :
    ∃ γ : ℕ → ι, (∀ s < C.card, γ s ∈ C) ∧
      (∀ s < C.card, ∀ s' < C.card, γ s = γ s' → s = s') ∧ (∀ c ∈ C, ∃ s < C.card, γ s = c) ∧
        ∀ s' < C.card, ∀ s ≤ s', f (γ s') ≤ f (γ s) := by
  classical
  let e₀ : Fin C.card → ι := fun i => (C.equivFin.symm i : ι)
  let τ := Tuple.sort fun i => OrderDual.toDual (f (e₀ i))
  have hs : Monotone fun i => OrderDual.toDual (f (e₀ (τ i))) :=
    Tuple.monotone_sort fun i => OrderDual.toDual (f (e₀ i))
  let γ : ℕ → ι := fun s => if h : s < C.card then e₀ (τ ⟨s, h⟩) else default
  have hγ : ∀ s (h : s < C.card), γ s = e₀ (τ ⟨s, h⟩) := fun s h => dif_pos h
  refine ⟨γ, fun s h => ?_, fun s h s' h' e => ?_, fun c hc => ?_, fun s' h' s hle => ?_⟩
  · rw [hγ s h]; exact Subtype.coe_prop _
  · rw [hγ s h, hγ s' h'] at e
    exact congrArg Fin.val (τ.injective (C.equivFin.symm.injective (Subtype.ext e)))
  · refine ⟨(τ.symm (C.equivFin ⟨c, hc⟩)).val, Fin.is_lt _, ?_⟩
    rw [hγ _ (Fin.is_lt _)]
    simp [e₀]
  · rw [hγ s (hle.trans_lt h'), hγ s' h']
    exact hs (show (⟨s, hle.trans_lt h'⟩ : Fin C.card) ≤ ⟨s', h'⟩ from hle)

/-- The coset `u + h ℤ` meets every residue class modulo `q` that agrees with `u` modulo
`gcd(h, q)`. -/
lemma exists_step {h q u ρ : ℕ} (hq : 0 < q) (hu : u ≡ ρ [MOD Nat.gcd h q]) :
    ∃ t, u + h * t ≡ ρ [MOD q] := by
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.mp hu)
  have hb := Nat.gcd_eq_gcd_ab h q
  refine ⟨((Nat.gcdA h q * z) % q).toNat, ?_⟩
  refine (Int.natCast_modEq_iff).mp ?_
  have h0 : 0 ≤ (Nat.gcdA h q * z) % q := Int.emod_nonneg _ (by lia)
  push_cast
  rw [Int.toNat_of_nonneg h0]
  have h1 : (h : ℤ) * ((Nat.gcdA h q * z) % q) ≡ h * (Nat.gcdA h q * z) [ZMOD q] :=
    (Int.mod_modEq _ _).mul_left _
  refine (h1.add_left _).trans ?_
  refine Int.modEq_iff_dvd.mpr ⟨Nat.gcdB h q * z, ?_⟩
  linear_combination hz + z * hb

/-- Position `w + d y` modulo `d K`. -/
lemma run_residue {d K : ℕ} (hd : 0 < d) {w y : ℕ} (hw : w < d) :
    (w + d * y) % (d * K) % d = w ∧
      (((w + d * y) % (d * K) / d : ℕ) : ZMod K) = (y : ZMod K) := by
  have h1 : (w + d * y) % (d * K) = w + d * (y % K) := by
    rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw,
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hw, zero_add]
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw, Nat.add_mul_div_left _ _ hd,
    Nat.div_eq_of_lt hw, zero_add, ZMod.natCast_mod]
  exact ⟨rfl, rfl⟩

/-- The vertices of the 4-cycle at `0`, as natural numbers. -/
def sqPts (a b : ℕ) : Finset ℕ := {0, a, a + b, b}

lemma sqPts_card (a b : ℕ) : (sqPts a b).card ≤ 4 := Finset.card_le_four

/-- The four vertices are different modulo `q`. -/
lemma sqPts_inj {q a b : ℕ} (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) (hs : ¬ q ∣ a + b)
    (hd : ¬ a ≡ b [MOD q]) : ∀ x ∈ sqPts a b, ∀ x' ∈ sqPts a b, x ≡ x' [MOD q] → x = x' := by
  have z : ∀ y, y ≡ 0 [MOD q] → q ∣ y := fun y h => (Nat.modEq_zero_iff_dvd).mp h
  have c1 : ∀ x y, x + y ≡ x [MOD q] → q ∣ y := fun x y h =>
    z y (Nat.ModEq.add_left_cancel' x h)
  have c2 : ∀ x y, x + y ≡ y [MOD q] → q ∣ x := fun x y h =>
    c1 y x (by rwa [add_comm] at h)
  intro x hx x' hx' h
  simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd (z _ h) ‹_›
    | exact absurd (z _ h.symm) ‹_›
    | exact absurd h hd
    | exact absurd h.symm hd
    | exact absurd (c1 _ _ h) ‹_›
    | exact absurd (c1 _ _ h.symm) ‹_›
    | exact absurd (c2 _ _ h) ‹_›
    | exact absurd (c2 _ _ h.symm) ‹_›

/-- **4-cycles of several pairs, no two of which meet a common residue class modulo `q`.** The
groups `(i, k)`, `k < h i / d i`, of runs of length `d i = gcd(h i, q)` are placed in the order `γ`. -/
theorem exists_thin_positions_of_enum {q p N : ℕ} (hq : 0 < q) (a b h : ℕ → ℕ)
    (ha : ∀ i < p, h i ∣ a i) (hb : ∀ i < p, h i ∣ b i) (γ : ℕ → Σ _ : ℕ, ℕ)
    (g1 : ∀ s < N, (γ s).1 < p) (g3 : ∀ i < p, ∀ k < h i / Nat.gcd (h i) q, ∃ s < N, γ s = ⟨i, k⟩)
    (hfit : ∀ s < N, ∑ j ∈ Finset.range s,
      16 * (Nat.gcd (h (γ s).1) q + Nat.gcd (h (γ j).1) q - 1) < q) :
    ∃ t : ℕ → ℕ → ℕ, ∀ i < p, ∀ i' < p, ∀ u < h i, ∀ u' < h i', ∀ x ∈ sqPts (a i) (b i),
      ∀ x' ∈ sqPts (a i') (b i'),
        u + h i * t i u + x ≡ u' + h i' * t i' u' + x' [MOD q] →
          i = i' ∧ u = u' ∧ x ≡ x' [MOD q] := by
  classical
  let d : ℕ → ℕ := fun i => if i < p then Nat.gcd (h i) q else q
  let K : ℕ → ℕ := fun i => q / d i
  have hdi : ∀ i < p, d i = Nat.gcd (h i) q := fun i hi => if_pos hi
  have hdq : ∀ i, d i ∣ q := fun i => by
    simp only [d]; split_ifs
    · exact Nat.gcd_dvd_right _ _
    · exact dvd_rfl
  have hd0 : ∀ i, 0 < d i := fun i => Nat.pos_of_dvd_of_pos (hdq i) hq
  have hqK : ∀ i, q = d i * K i := fun i => (Nat.mul_div_cancel' (hdq i)).symm
  have hK0 : ∀ i, 0 < K i := fun i => Nat.div_pos (Nat.le_of_dvd hq (hdq i)) (hd0 i)
  have : ∀ i, NeZero (K i) := fun i => ⟨(hK0 i).ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  let e : ℕ → ℕ := fun i => h i / d i
  have hdh : ∀ i < p, d i ∣ h i := fun i hi => hdi i hi ▸ Nat.gcd_dvd_left _ _
  have hhe : ∀ i < p, h i = d i * e i := fun i hi => (Nat.mul_div_cancel' (hdh i hi)).symm
  let ix : ℕ → ℕ := fun s => if s < N then (γ s).1 else p
  have hix : ∀ s < N, ix s = (γ s).1 := fun s hs => if_pos hs
  let T : ∀ i, Finset (ZMod (K i)) := fun i =>
    (sqPts (a i) (b i)).image fun x => ((x / d i : ℕ) : ZMod (K i))
  have hT : ∀ i, (T i).card ≤ 4 := fun i => Finset.card_image_le.trans (sqPts_card _ _)
  let S : ∀ s, Finset (ZMod (K (ix s))) := fun s => if s < N then T (ix s) else ∅
  have hS : ∀ s, (S s).card ≤ 4 := fun s => by
    simp only [S]; split_ifs
    · exact hT _
    · simp
  obtain ⟨τ, hτ⟩ := exists_block_shifts' (n := q) (fun s => d (ix s)) (fun s => K (ix s)) S
    (fun s => hqK _) (fun s => hd0 _) N
    (fun j _ => by
      have h1 : ix N = p := if_neg (lt_irrefl N)
      have h2 : d p = q := if_neg (lt_irrefl p)
      simp only [h1, h2]; exact Nat.le_of_dvd hq (hdq _))
    (fun s hs => by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun j hj => ?_) (hfit s hs)
      have hj := (Finset.mem_range.mp hj).trans hs
      rw [← hdi _ (g1 s hs), ← hdi _ (g1 j hj), ← hix s hs, ← hix j hj]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hS j) (hS s)))
    (by
      have : S N = ∅ := if_neg (lt_irrefl N)
      rw [this, Finset.card_empty, mul_zero]
      exact hK0 _)
  -- the run that contains `u`
  have hσ : ∀ i k, ∃ s, i < p → k < e i → s < N ∧ γ s = ⟨i, k⟩ := by
    intro i k
    by_cases h1 : i < p ∧ k < e i
    · obtain ⟨s, hs, h2⟩ := g3 i h1.1 k (by rw [← hdi i h1.1]; exact h1.2)
      exact ⟨s, fun _ _ => ⟨hs, h2⟩⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose σ hσ using hσ
  have hlt : ∀ i < p, ∀ u < h i, u / d i < e i := fun i hi u hu => by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← hhe i hi]; exact hu
  -- the positions
  have hpos : ∀ i u, ∃ t, i < p → u + h i * t ≡
      u % d i + d i * (τ (σ i (u / d i)) (u % d i)).val [MOD q] := by
    intro i u
    by_cases hi : i < p
    · obtain ⟨t, ht⟩ := exists_step (h := h i) (q := q) (u := u)
        (ρ := u % d i + d i * (τ (σ i (u / d i)) (u % d i)).val) hq (by
          rw [← hdi i hi]
          change u % d i = _ % d i
          rw [Nat.add_mul_mod_self_left, Nat.mod_mod])
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using hpos
  have hdx : ∀ i < p, ∀ x ∈ sqPts (a i) (b i), d i ∣ x := by
    intro i hi x hx
    have h1 := (hdh i hi).trans (ha i hi)
    have h2 := (hdh i hi).trans (hb i hi)
    simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [dvd_zero _, h1, dvd_add h1 h2, h2]
  -- a vertex at the position given by `τ s` lies in the run `s`
  have hrun : ∀ s < N, ∀ i, ix s = i → ∀ u v, ∀ x ∈ sqPts (a i) (b i), d i ∣ x →
      v ≡ u % d i + d i * (τ s (u % d i)).val [MOD q] →
        (v + x) % q % d i = u % d i ∧
          InSquare (fun s => d (ix s)) (fun s => K (ix s)) S s (τ s ((v + x) % q % d (ix s)))
            ((v + x) % q) := by
    intro s hs i hi u v x hx hdvd hv
    subst hi
    have h1 : v + x ≡ u % d (ix s) + d (ix s) * ((τ s (u % d (ix s))).val + x / d (ix s))
        [MOD d (ix s) * K (ix s)] := by
      rw [← hqK, mul_add, ← add_assoc, Nat.mul_div_cancel' hdvd]
      exact hv.add_right x
    obtain ⟨r1, r2⟩ := run_residue (K := K (ix s)) (hd0 (ix s))
      (y := (τ s (u % d (ix s))).val + x / d (ix s)) (Nat.mod_lt u (hd0 _))
    have h2 : (v + x) % q = _ := (congrArg (_ % ·) (hqK (ix s))).trans h1
    refine ⟨by rw [h2]; exact r1, ?_⟩
    unfold InSquare
    rw [h2, r1, r2]
    push_cast
    rw [ZMod.natCast_zmod_val, add_sub_cancel_left]
    simp only [S, if_pos hs]
    exact Finset.mem_image_of_mem _ hx
  refine ⟨t, fun i hi i' hi' u hu u' hu' x hx x' hx' he => ?_⟩
  have he : (u + h i * t i u + x) % q = (u' + h i' * t i' u' + x') % q := he
  obtain ⟨n1, e1⟩ := hσ i (u / d i) hi (hlt i hi u hu)
  obtain ⟨n2, e2⟩ := hσ i' (u' / d i') hi' (hlt i' hi' u' hu')
  obtain ⟨r1, m1⟩ := hrun _ n1 i (by rw [hix _ n1, e1]) u _ x hx (hdx i hi x hx) (ht i u hi)
  obtain ⟨r2, m2⟩ :=
    hrun _ n2 i' (by rw [hix _ n2, e2]) u' _ x' hx' (hdx i' hi' x' hx') (ht i' u' hi')
  rcases Nat.lt_trichotomy (σ i (u / d i)) (σ i' (u' / d i')) with hs | hs | hs
  · rw [← he] at m2
    exact absurd m2 (hτ _ _ hs n2.le _ (Nat.mod_lt _ hq) m1)
  · rw [hs, e2] at e1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp e1
    have h2 := eq_of_heq h2
    rw [he] at r1
    have huu : u = u' := by
      rw [← Nat.mod_add_div u (d i'), ← Nat.mod_add_div u' (d i'), ← r1, r2, h2]
    subst huu
    exact ⟨rfl, rfl, Nat.ModEq.add_left_cancel' _ he⟩
  · rw [he] at m1
    exact absurd m1 (hτ _ _ hs n1.le _ (Nat.mod_lt _ hq) m2)

/-- The groups of runs of all pairs. -/
def runGroups (q p : ℕ) (h : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range p).sigma fun i => Finset.range (h i / Nat.gcd (h i) q)

lemma mem_runGroups {q p : ℕ} {h : ℕ → ℕ} (c : Σ _ : ℕ, ℕ) :
    c ∈ runGroups q p h ↔ c.1 < p ∧ c.2 < h c.1 / Nat.gcd (h c.1) q := by
  simp only [runGroups, Finset.mem_sigma, Finset.mem_range]

/-- `exists_thin_positions` for pairs of large order: the long runs are placed first. -/
theorem exists_thin_positions {q p : ℕ} (hq : 0 < q) (a b h : ℕ → ℕ)
    (ha : ∀ i < p, h i ∣ a i) (hb : ∀ i < p, h i ∣ b i) (hbig : ∀ i < p, 32 * p * h i ≤ q) :
    ∃ t : ℕ → ℕ → ℕ, ∀ i < p, ∀ i' < p, ∀ u < h i, ∀ u' < h i', ∀ x ∈ sqPts (a i) (b i),
      ∀ x' ∈ sqPts (a i') (b i'),
        u + h i * t i u + x ≡ u' + h i' * t i' u' + x' [MOD q] →
          i = i' ∧ u = u' ∧ x ≡ x' [MOD q] := by
  classical
  let d : ℕ → ℕ := fun i => Nat.gcd (h i) q
  have hd0 : ∀ i, 0 < d i := fun i => Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_antitone_enum (runGroups q p h) fun c => d c.1
  set N := (runGroups q p h).card with hN
  have hsum : 32 * ∑ s ∈ Finset.range N, d (γ s).1 ≤ q := by
    have h1 : ∑ s ∈ Finset.range N, d (γ s).1 = ∑ c ∈ runGroups q p h, d c.1 := by
      refine Finset.sum_bij (fun s _ => γ s) (fun s hs => g1 s (Finset.mem_range.mp hs))
        (fun s hs s' hs' => g2 s (Finset.mem_range.mp hs) s' (Finset.mem_range.mp hs'))
        (fun c hc => ?_) fun _ _ => rfl
      obtain ⟨s, hs, rfl⟩ := g3 c hc
      exact ⟨s, Finset.mem_range.mpr hs, rfl⟩
    have h2 : ∑ c ∈ runGroups q p h, d c.1 = ∑ i ∈ Finset.range p, h i := by
      simp only [runGroups, Finset.sum_sigma, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; rw [h1, h2]; simp
    rw [h1, h2]
    refine Nat.le_of_mul_le_mul_left ?_ h0
    calc p * (32 * ∑ i ∈ Finset.range p, h i) = ∑ i ∈ Finset.range p, 32 * p * h i := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ p * q := by
          simpa using Finset.sum_le_card_nsmul (Finset.range p) (fun i => 32 * p * h i) q
            fun i hi => hbig i (Finset.mem_range.mp hi)
  refine exists_thin_positions_of_enum hq a b h ha hb γ
    (fun s hs => ((mem_runGroups _).mp (g1 s hs)).1)
    (fun i hi k hk => g3 ⟨i, k⟩ ((mem_runGroups _).mpr ⟨hi, hk⟩)) fun s hs => ?_
  have hterm : ∀ j ∈ Finset.range s, 16 * (d (γ s).1 + d (γ j).1 - 1) ≤ 32 * d (γ j).1 := by
    intro j hj
    have : d (γ s).1 ≤ d (γ j).1 := g4 s hs j (Finset.mem_range.mp hj).le
    lia
  refine (Finset.sum_le_sum hterm).trans_lt ?_
  rw [← Finset.mul_sum]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ (by norm_num)) hsum
  exact Finset.sum_lt_sum_of_subset (i := s) (Finset.range_subset_range.mpr hs.le)
    (Finset.mem_range.mpr hs) (by simp) (hd0 _) fun _ _ _ => Nat.zero_le _

/-- `exists_thin_positions` with exact conditions: the pairs are placed in the given order. -/
theorem exists_thin_positions_of_fit {q p : ℕ} (hq : 0 < q) (a b h : ℕ → ℕ)
    (ha : ∀ i < p, h i ∣ a i) (hb : ∀ i < p, h i ∣ b i)
    (hfit : ∀ i < p, 16 * (∑ j ∈ Finset.range i, h j / Nat.gcd (h j) q *
      (Nat.gcd (h i) q + Nat.gcd (h j) q - 1) +
        (h i / Nat.gcd (h i) q - 1) * (2 * Nat.gcd (h i) q - 1)) < q) :
    ∃ t : ℕ → ℕ → ℕ, ∀ i < p, ∀ i' < p, ∀ u < h i, ∀ u' < h i', ∀ x ∈ sqPts (a i) (b i),
      ∀ x' ∈ sqPts (a i') (b i'),
        u + h i * t i u + x ≡ u' + h i' * t i' u' + x' [MOD q] →
          i = i' ∧ u = u' ∧ x ≡ x' [MOD q] := by
  classical
  let d : ℕ → ℕ := fun i => Nat.gcd (h i) q
  obtain ⟨γ, g1, g2, g3, g4⟩ := exists_antitone_enum (runGroups q p h) fun c => p - c.1
  refine exists_thin_positions_of_enum hq a b h ha hb γ
    (fun s hs => ((mem_runGroups _).mp (g1 s hs)).1)
    (fun i hi k hk => g3 ⟨i, k⟩ ((mem_runGroups _).mpr ⟨hi, hk⟩)) fun s hs => ?_
  have hs1 := (mem_runGroups _).mp (g1 s hs)
  refine lt_of_le_of_lt ?_ (hfit _ hs1.1)
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  -- the groups before `γ s` belong to earlier pairs, or to the same pair
  let i := (γ s).1
  let F : (Σ _ : ℕ, ℕ) → ℕ := fun c => d i + d c.1 - 1
  let A : Finset (Σ _ : ℕ, ℕ) := (Finset.range i).sigma fun j => Finset.range (h j / d j)
  let B : Finset (Σ _ : ℕ, ℕ) := ((Finset.range (h i / d i)).erase (γ s).2).image fun k => ⟨i, k⟩
  have hsub : (Finset.range s).image γ ⊆ A ∪ B := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    have hj := Finset.mem_range.mp hj
    have hj1 := (mem_runGroups _).mp (g1 j (hj.trans hs))
    have hle : p - (γ s).1 ≤ p - (γ j).1 := g4 s hs j hj.le
    rcases Nat.lt_or_ge (γ j).1 i with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr hj1.2⟩)
    · have he : (γ j).1 = i := by lia
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(γ j).2, ?_, ?_⟩)
      · refine Finset.mem_erase.mpr ⟨fun h2 => hj.ne ?_, Finset.mem_range.mpr ?_⟩
        · exact g2 j (hj.trans hs) s hs (Sigma.ext he (heq_of_eq h2))
        · rw [← he]; exact hj1.2
      · exact Sigma.ext he.symm HEq.rfl
  calc ∑ j ∈ Finset.range s, (d i + d (γ j).1 - 1) = ∑ c ∈ (Finset.range s).image γ, F c := by
        rw [Finset.sum_image fun x hx y hy hxy => g2 x ((Finset.mem_range.mp hx).trans hs) y
          ((Finset.mem_range.mp hy).trans hs) hxy]
    _ ≤ ∑ c ∈ A ∪ B, F c := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ c ∈ A, F c + ∑ c ∈ B, F c := by
        rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
    _ ≤ _ := by
        refine Nat.add_le_add (le_of_eq ?_) ?_
        · simp only [A, F, Finset.sum_sigma, Finset.sum_const, Finset.card_range, smul_eq_mul, d]
          rfl
        · refine (Finset.sum_le_card_nsmul B F (2 * d i - 1) fun c hc => ?_).trans ?_
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
            simp only [F]; lia
          · rw [smul_eq_mul]
            refine Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_)
            rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hs1.2), Finset.card_range]

end EcdCirculants
