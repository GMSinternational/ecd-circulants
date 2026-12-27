import EcdCirculants.VertexShifts
import Mathlib.Tactic.Positivity

/-!
# 4-cycles of several pairs that meet disjoint sets of residue classes

`n = q m`.  Each of the `p` pairs `a i, b i` needs a 4-cycle in every coset of the subgroup of index
`h i = gcd(n, a i, b i)`.  If `32 p m ^ 2 h i ≤ n` for all `i`, the 4-cycles can be chosen such that
vertices of different 4-cycles are never congruent modulo `q` (`exists_thin_positions`).

Modulo `q`, the 4-cycles of pair `i` form runs of length `d i = gcd(h i, q)`; there are `h i / d i`
4-cycles over each residue modulo `d i`, which are first separated in `ZMod (q / d i)`
(`exists_offsets`).  The pairs are then separated by `exists_block_shifts'`.
-/

namespace EcdCirculants

/-- `e` disjoint translates of `T`. -/
lemma exists_offsets {K : ℕ} [NeZero K] (T : Finset (ZMod K)) (e : ℕ)
    (h : e * (T.card * T.card) ≤ K) :
    ∃ c : ℕ → ZMod K, ∀ j < e, ∀ j' < e, ∀ x ∈ T, ∀ x' ∈ T, c j + x = c j' + x' → j = j' := by
  classical
  suffices H : ∀ k ≤ e, ∃ c : ℕ → ZMod K, ∀ j < k, ∀ j' < j, ∀ x ∈ T, ∀ x' ∈ T,
      c j + x ≠ c j' + x' by
    obtain ⟨c, hc⟩ := H e le_rfl
    refine ⟨c, fun j hj j' hj' x hx x' hx' he => ?_⟩
    rcases Nat.lt_trichotomy j j' with hlt | heq | hlt
    · exact absurd he.symm (hc j' hj' j hlt x' hx' x hx)
    · exact heq
    · exact absurd he (hc j hj j' hlt x hx x' hx')
  intro k
  induction k with
  | zero => exact fun _ => ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc⟩ := ih (by lia)
    let B : Finset (ZMod K) := (Finset.range k).biUnion fun j' =>
      (T ×ˢ T).image fun y => c j' + y.2 - y.1
    have hB : B.card < K := by
      have h1 : B.card ≤ k * (T.card * T.card) := by
        have := Finset.card_biUnion_le_card_mul (Finset.range k)
          (fun j' => (T ×ˢ T).image fun y => c j' + y.2 - y.1) (T.card * T.card)
          fun j' _ => Finset.card_image_le.trans (Finset.card_product _ _).le
        simpa using this
      have hK := Nat.pos_of_ne_zero (NeZero.ne K)
      rcases Nat.eq_zero_or_pos (T.card * T.card) with h0 | h0
      · rw [h0] at h1; lia
      · have h2 : k * (T.card * T.card) + T.card * T.card ≤ K := by
          rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ hk).trans h
        lia
    obtain ⟨t, ht⟩ := exists_free B hB
    refine ⟨Function.update c k t, fun j hj j' hj' x hx x' hx' he => ?_⟩
    rw [Function.update_of_ne (by lia : j' ≠ k)] at he
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [Function.update_of_ne hj.ne] at he
      exact hc j hj j' hj' x hx x' hx' he
    · rw [Function.update_self] at he
      exact ht (Finset.mem_biUnion.mpr ⟨j', Finset.mem_range.mpr hj', Finset.mem_image.mpr
        ⟨(x, x'), Finset.mem_product.mpr ⟨hx, hx'⟩, by linear_combination -he⟩⟩)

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

/-- **4-cycles of several pairs, no two of which meet a common residue class modulo `q`.** -/
theorem exists_thin_positions {q m p : ℕ} (hq : 0 < q) (hm : 0 < m) (a b h : ℕ → ℕ)
    (hn : ∀ i < p, h i ∣ q * m) (ha : ∀ i < p, h i ∣ a i)
    (hb : ∀ i < p, h i ∣ b i) (hbig : ∀ i < p, 32 * p * m * h i ≤ q) :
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
  have hem : ∀ i < p, e i ≤ m := by
    intro i hi
    have hco : Nat.Coprime (e i) (K i) := by
      have := Nat.coprime_div_gcd_div_gcd (m := h i) (n := q) (Nat.gcd_pos_of_pos_right _ hq)
      simpa only [e, K, hdi i hi] using this
    refine Nat.le_of_dvd hm (hco.dvd_of_dvd_mul_left ?_)
    have h1 := hn i hi
    rw [hhe i hi] at h1
    conv at h1 => rhs; rw [hqK i]
    rw [mul_assoc] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (hd0 i) h1
  -- the 4-cycle in `ZMod (K i)` and its `e i` disjoint translates
  let T : ∀ i, Finset (ZMod (K i)) := fun i =>
    (sqPts (a i) (b i)).image fun x => ((x / d i : ℕ) : ZMod (K i))
  have hT : ∀ i, (T i).card ≤ 4 := fun i => Finset.card_image_le.trans (sqPts_card _ _)
  have hoff : ∀ i, ∃ c : ℕ → ZMod (K i), i < p → ∀ j < e i, ∀ j' < e i, ∀ x ∈ T i, ∀ x' ∈ T i,
      c j + x = c j' + x' → j = j' := by
    intro i
    by_cases hi : i < p
    · obtain ⟨c, hc⟩ := exists_offsets (T i) (e i) (by
        have h1 : e i * ((T i).card * (T i).card) ≤ e i * 16 :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (hT i) (hT i))
        refine h1.trans ?_
        have h2 := hbig i hi
        have h3 : 16 * h i ≤ q := by
          refine le_trans ?_ h2
          have : 1 ≤ p * m := Nat.mul_pos (by lia) hm
          calc 16 * h i ≤ 32 * (1 * h i) := by lia
            _ ≤ 32 * (p * m * h i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
            _ = 32 * p * m * h i := by ring
        rw [hhe i hi] at h3
        conv at h3 => rhs; rw [hqK i]
        refine Nat.le_of_mul_le_mul_left ?_ (hd0 i)
        calc d i * (e i * 16) = 16 * (d i * e i) := by ring
          _ ≤ _ := h3)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose c hc using hoff
  let S : ∀ i, Finset (ZMod (K i)) := fun i =>
    if i < p then (Finset.range (e i)).biUnion fun j => (T i).image fun x => c i j + x else ∅
  have hS : ∀ i < p, (S i).card ≤ e i * 4 := fun i hi => by
    simp only [S, if_pos hi]
    have := Finset.card_biUnion_le_card_mul (Finset.range (e i))
      (fun j => (T i).image fun x => c i j + x) 4 fun j _ => Finset.card_image_le.trans (hT i)
    simpa using this
  obtain ⟨τ, hτ⟩ := exists_block_shifts' (n := q) d K S hqK hd0 p
    (fun j hj => by
      have : d p = q := if_neg (lt_irrefl p)
      rw [this]; exact Nat.le_of_dvd hq (hdq j))
    (fun i hi => by
      -- every term times `p` is at most `q`
      have hterm : ∀ j ∈ Finset.range i,
          (S j).card * (S i).card * (d i + d j - 1) ≤ 16 * m * (h i + h j) := by
        intro j hj
        have hj : j < p := (Finset.mem_range.mp hj).trans hi
        calc (S j).card * (S i).card * (d i + d j - 1)
            ≤ (e j * 4) * (e i * 4) * (d i + d j) :=
              Nat.mul_le_mul (Nat.mul_le_mul (hS j hj) (hS i hi)) (Nat.sub_le _ _)
          _ = 16 * (e j * (d i * e i) + e i * (d j * e j)) := by ring
          _ = 16 * (e j * h i + e i * h j) := by rw [← hhe i hi, ← hhe j hj]
          _ ≤ 16 * (m * h i + m * h j) := Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.mul_le_mul_right _ (hem j hj))
                (Nat.mul_le_mul_right _ (hem i hi)))
          _ = _ := by ring
      have hp : p * ∑ j ∈ Finset.range i, (S j).card * (S i).card * (d i + d j - 1) ≤ i * q := by
        rw [Finset.mul_sum]
        have := Finset.sum_le_card_nsmul (Finset.range i)
          (fun j => p * ((S j).card * (S i).card * (d i + d j - 1))) q fun j hj => by
            have h1 := hbig i hi
            have h2 := hbig j ((Finset.mem_range.mp hj).trans hi)
            refine (Nat.mul_le_mul_left p (hterm j hj)).trans ?_
            have : p * (16 * m * (h i + h j)) * 2 = 32 * p * m * h i + 32 * p * m * h j := by ring
            lia
        simpa using this
      have hlt : i * q < p * q := Nat.mul_lt_mul_of_pos_right hi hq
      exact Nat.lt_of_mul_lt_mul_left (hp.trans_lt hlt))
    (by
      have : S p = ∅ := if_neg (lt_irrefl p)
      rw [this, Finset.card_empty, mul_zero]
      exact hK0 p)
  -- the positions
  have hpos : ∀ i u, ∃ t, i < p → u + h i * t ≡
      u % d i + d i * (c i (u / d i) + τ i (u % d i)).val [MOD q] := by
    intro i u
    by_cases hi : i < p
    · obtain ⟨t, ht⟩ := exists_step (h := h i) (q := q) (u := u)
        (ρ := u % d i + d i * (c i (u / d i) + τ i (u % d i)).val) hq (by
          rw [← hdi i hi]
          change u % d i = _ % d i
          rw [Nat.add_mul_mod_self_left, Nat.mod_mod])
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using hpos
  -- the residue of a vertex
  have hres : ∀ i < p, ∀ u < h i, ∀ x ∈ sqPts (a i) (b i), ∃ r < q,
      (u + h i * t i u + x) % q = r ∧ r % d i = u % d i ∧
        ((r / d i : ℕ) : ZMod (K i)) - τ i (r % d i) =
          c i (u / d i) + ((x / d i : ℕ) : ZMod (K i)) := by
    intro i hi u hu x hx
    have hdx : d i ∣ x := by
      have h1 := (hdh i hi).trans (ha i hi)
      have h2 := (hdh i hi).trans (hb i hi)
      simp only [sqPts, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [dvd_zero _, h1, dvd_add h1 h2, h2]
    have h1 : u + h i * t i u + x ≡
        u % d i + d i * ((c i (u / d i) + τ i (u % d i)).val + x / d i) [MOD d i * K i] := by
      rw [← hqK i, mul_add, ← add_assoc, Nat.mul_div_cancel' hdx]
      exact (ht i u hi).add_right x
    obtain ⟨r1, r2⟩ := run_residue (K := K i) (hd0 i)
      (y := (c i (u / d i) + τ i (u % d i)).val + x / d i) (Nat.mod_lt u (hd0 i))
    have h2 : (u + h i * t i u + x) % q = _ := (congrArg (_ % ·) (hqK i)).trans h1
    refine ⟨_, Nat.mod_lt _ hq, rfl, ?_, ?_⟩
    · rw [h2]; exact r1
    · rw [h2, r1, r2]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
  have hmem : ∀ i < p, ∀ u < h i, ∀ x ∈ sqPts (a i) (b i),
      InSquare d K S i (τ i ((u + h i * t i u + x) % q % d i)) ((u + h i * t i u + x) % q) := by
    intro i hi u hu x hx
    obtain ⟨r, -, hr, -, h2⟩ := hres i hi u hu x hx
    unfold InSquare
    rw [hr, h2]
    simp only [S, if_pos hi]
    refine Finset.mem_biUnion.mpr ⟨u / d i, Finset.mem_range.mpr ?_, Finset.mem_image.mpr
      ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩⟩
    refine Nat.div_lt_of_lt_mul ?_
    rw [← hhe i hi]; exact hu
  refine ⟨t, fun i hi i' hi' u hu u' hu' x hx x' hx' he => ?_⟩
  have he : (u + h i * t i u + x) % q = (u' + h i' * t i' u' + x') % q := he
  have m1 := hmem i hi u hu x hx
  have m2 := hmem i' hi' u' hu' x' hx'
  rcases Nat.lt_trichotomy i i' with hlt | heq | hlt
  · rw [← he] at m2
    exact absurd m2 (hτ i i' hlt hi'.le _ (Nat.mod_lt _ hq) m1)
  · subst heq
    obtain ⟨r, -, hr, h1, h2⟩ := hres i hi u hu x hx
    obtain ⟨r', -, hr', h1', h2'⟩ := hres i hi u' hu' x' hx'
    obtain rfl : r = r' := hr.symm.trans (he.trans hr')
    have hw : u % d i = u' % d i := h1.symm.trans h1'
    have hlt : ∀ v < h i, v / d i < e i := fun v hv => by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hhe i hi]; exact hv
    have hj := hc i hi _ (hlt u hu) _ (hlt u' hu') _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩) _
      (Finset.mem_image.mpr ⟨x', hx', rfl⟩) (h2.symm.trans h2')
    have huu : u = u' := by rw [← Nat.mod_add_div u (d i), ← Nat.mod_add_div u' (d i), hw, hj]
    subst huu
    exact ⟨rfl, rfl, Nat.ModEq.add_left_cancel' _ he⟩
  · rw [he] at m1
    exact absurd m1 (hτ i' i hlt hi.le _ (Nat.mod_lt _ hq) m2)

end EcdCirculants
