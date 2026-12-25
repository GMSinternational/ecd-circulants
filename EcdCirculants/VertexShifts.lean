import EcdCirculants.BlockShifts

/-!
# Placing the last classes by arbitrary translations

In `BlockShifts.lean` a whole block is translated by a multiple of its index `g i`. Here it is
translated by an arbitrary vertex `s : ZMod n`. A run of length `g j` and a run of length `g i`
then meet for `g i + g j - 1` translations only, so that the condition for block `i` becomes
`∑_{j<i} |S j| |S i| (g i + g j - 1) < n`. The last block is again translated in every coset
separately.
-/

namespace EcdCirculants

section

variable {n : ℕ} [NeZero n] (g m : ℕ → ℕ) [∀ i, NeZero (m i)] (S : ∀ i, Finset (ZMod (m i)))

/-- The translation by the vertex `s`, as a translation of every coset. -/
def vertexShift (i : ℕ) (s : ZMod n) (r : ℕ) : ZMod (m i) :=
  ((s.val / g i : ℕ) : ZMod (m i)) + if r < s.val % g i then 1 else 0

/-- `x` lies in one of the runs of block `i`, translated by the vertex `s`. -/
def InRun (i : ℕ) (s : ZMod n) (z : ZMod (m i)) (x : ℕ) : Prop :=
  ∃ u < g i, (x : ZMod n) = s + (g i : ZMod n) * (z.val : ZMod n) + (u : ZMod n)

lemma exists_inRun (hn : ∀ i, n = g i * m i) (hg : ∀ i, 0 < g i) (i : ℕ) (s : ZMod n) (x : ℕ)
    (h : InSquare g m S i (vertexShift g m i s (x % g i)) x) : ∃ z ∈ S i, InRun g m i s z x := by
  refine ⟨_, h, ?_⟩
  set δ : ℕ := if x % g i < s.val % g i then 1 else 0 with hδ
  set z : ZMod (m i) := ((x / g i : ℕ) : ZMod (m i)) - vertexShift g m i s (x % g i) with hz
  have hzc : ((z.val : ℤ) : ZMod (m i)) =
      (((x / g i : ℕ) : ℤ) - ((s.val / g i : ℕ) : ℤ) - (δ : ℤ) : ℤ) := by
    simp only [Int.cast_sub, Int.cast_natCast]
    rw [ZMod.natCast_zmod_val, hz, vertexShift, hδ]
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero] <;> ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hzc
  have h1 : (g i : ℤ) * ((x / g i : ℕ) : ℤ) + ((x % g i : ℕ) : ℤ) = x := by
    exact_mod_cast Nat.div_add_mod x (g i)
  have h2 : (g i : ℤ) * ((s.val / g i : ℕ) : ℤ) + ((s.val % g i : ℕ) : ℤ) = s.val := by
    exact_mod_cast Nat.div_add_mod s.val (g i)
  have l1 := Nat.mod_lt x (hg i)
  have l2 := Nat.mod_lt s.val (hg i)
  have hu : ((g i * δ + x % g i - s.val % g i : ℕ) : ℤ) =
      (g i : ℤ) * δ + ((x % g i : ℕ) : ℤ) - ((s.val % g i : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by rw [hδ]; split_ifs <;> lia)]
    push_cast
    ring
  refine ⟨g i * δ + x % g i - s.val % g i, by rw [hδ]; split_ifs <;> lia, ?_⟩
  have hs : (s : ZMod n) = ((s.val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hN : (n : ℤ) = g i * m i := by exact_mod_cast hn i
  have e : (x : ℤ) = s.val + g i * z.val + ((g i * δ + x % g i - s.val % g i : ℕ) : ℤ) + n * k := by
    rw [hu, hN]
    linear_combination -h1 + h2 + (g i : ℤ) * hk
  have e' := congrArg (Int.cast : ℤ → ZMod n) e
  push_cast at e'
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at e'
  exact e'

omit [∀ i, NeZero (m i)] in
/-- One translation by a vertex for a whole block. -/
lemma exists_vertex_shift (i : ℕ) (s : ℕ → ZMod n)
    (h : ∑ j ∈ Finset.range i, (S j).card * (S i).card * (g i + g j - 1) < n) :
    ∃ t : ZMod n, ∀ j < i, ∀ x : ℕ, ∀ z ∈ S j, ∀ z' ∈ S i,
      InRun g m j (s j) z x → ¬ InRun g m i t z' x := by
  classical
  let B : Finset (ZMod n) := (Finset.range i).biUnion fun j =>
    ((S j ×ˢ S i) ×ˢ Finset.range (g i + g j - 1)).image fun p =>
      s j + (g j : ZMod n) * (p.1.1.val : ZMod n) - (g i : ZMod n) * (p.1.2.val : ZMod n)
        - ((g i - 1 : ℕ) : ZMod n) + (p.2 : ZMod n)
  have hB : B.card < n := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)) h
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_product]
  obtain ⟨t, ht⟩ := exists_free B hB
  refine ⟨t, fun j hj x z hz z' hz' ⟨u, hu, hxu⟩ ⟨v, hv, hxv⟩ => ht ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr
    ⟨((z, z'), g i - 1 - v + u), ?_, ?_⟩⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hz, hz'⟩, by lia⟩
  · have hc : ((g i - 1 - v + u : ℕ) : ZMod n) = ((g i - 1 : ℕ) : ZMod n) - v + u := by
      rw [Nat.cast_add, Nat.cast_sub (by lia)]
    simp only [hc]
    linear_combination hxv - hxu

omit [NeZero n] in
/-- The last block, translated in every coset separately, against blocks translated by vertices. -/
lemma exists_coset_shift' (hn : ∀ i, n = g i * m i) (i : ℕ)
    (hle : ∀ j < i, g j ≤ g i) (s : ℕ → ZMod n)
    (h : (∑ j ∈ Finset.range i, (S j).card) * (S i).card < m i) (r : ℕ) :
    ∃ t : ZMod (m i), ∀ j < i, ∀ x < n, x % g i = r →
      (∃ z ∈ S j, InRun g m j (s j) z x) → ¬ InSquare g m S i t x := by
  classical
  let Q : ∀ j, ZMod (m j) → ℕ → Prop := fun j z x => x < n ∧ x % g i = r ∧ InRun g m j (s j) z x
  let q : ∀ j, ZMod (m j) → ℕ := fun j z => if h : ∃ x, Q j z x then h.choose else 0
  have hq : ∀ j < i, ∀ z x, Q j z x → q j z = x := by
    intro j hj z x hx
    have hex : ∃ x, Q j z x := ⟨x, hx⟩
    have e : q j z = hex.choose := dif_pos hex
    rw [e]
    obtain ⟨h1, h2, u, hu, hxu⟩ := hex.choose_spec
    obtain ⟨h3, h4, v, hv, hxv⟩ := hx
    generalize hex.choose = y at *
    have hd : ((y + v : ℕ) : ZMod n) = ((x + u : ℕ) : ZMod n) := by
      push_cast
      linear_combination hxu - hxv
    have hmod : y + v ≡ x + u [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hd
    have hmi : y + v ≡ x + u [MOD g i] := hmod.of_dvd ⟨m i, hn i⟩
    have hyx : y ≡ x [MOD g i] := h2.trans h4.symm
    have huv : v ≡ u [MOD g i] := Nat.ModEq.add_left_cancel hyx hmi
    have := hle j hj
    have huv' : v = u := Nat.ModEq.eq_of_lt_of_lt huv (by lia) (by lia)
    subst huv'
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' v hmod) h1 h3
  let B : Finset (ZMod (m i)) := (Finset.range i).biUnion fun j =>
    ((S j) ×ˢ (S i)).image fun p => ((q j p.1 / g i : ℕ) : ZMod (m i)) - p.2
  have hB : B.card < m i := by
    refine lt_of_le_of_lt ?_ h
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      Finset.card_image_le.trans (Finset.card_product _ _).le
  obtain ⟨t, ht⟩ := exists_free B hB
  refine ⟨t, fun j hj x hx hr ⟨z, hz, hxz⟩ hxi => ht ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr
    ⟨(z, ((x / g i : ℕ) : ZMod (m i)) - t), Finset.mem_product.mpr ⟨hz, hxi⟩, ?_⟩⟩
  simp only [hq j hj z x ⟨hx, hr, hxz⟩, sub_sub_cancel]

/-- **Translations for all blocks, by vertices.** Blocks `0, …, q`, where `g q` is the largest
index. Blocks `i < q` need `∑_{j<i} |S j| |S i| (g i + g j - 1) < n`. -/
theorem exists_block_shifts' (hn : ∀ i, n = g i * m i) (hg : ∀ i, 0 < g i) (q : ℕ)
    (hle : ∀ j < q, g j ≤ g q)
    (h : ∀ i < q, ∑ j ∈ Finset.range i, (S j).card * (S i).card * (g i + g j - 1) < n)
    (hq : (∑ j ∈ Finset.range q, (S j).card) * (S q).card < m q) :
    ∃ t : ∀ i, ℕ → ZMod (m i), ∀ j i, j < i → i ≤ q → ∀ x < n,
      InSquare g m S j (t j (x % g j)) x → ¬ InSquare g m S i (t i (x % g i)) x := by
  classical
  have key : ∀ k ≤ q, ∃ s : ℕ → ZMod n, ∀ j i, j < i → i < k → ∀ x : ℕ, ∀ z ∈ S j, ∀ z' ∈ S i,
      InRun g m j (s j) z x → ¬ InRun g m i (s i) z' x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs⟩ := ih (by lia)
      obtain ⟨t, ht⟩ := exists_vertex_shift g m S k s (h k (by lia))
      refine ⟨Function.update s k t, fun j i hji hi => ?_⟩
      rw [Function.update_of_ne (by lia : j ≠ k)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        exact hs j i hji hi
      · rw [Function.update_self]
        exact ht j hji
  obtain ⟨s, hs⟩ := key q le_rfl
  choose u hu using exists_coset_shift' g m S hn q hle s hq
  refine ⟨fun i r => if h : i = q then h ▸ u r else vertexShift g m i (s i) r,
    fun j i hji hi x hx hxj => ?_⟩
  have e1 : (if h : j = q then h ▸ u (x % g j) else vertexShift g m j (s j) (x % g j)) =
      vertexShift g m j (s j) (x % g j) := dif_neg (by lia)
  simp only [e1] at hxj
  obtain ⟨z, hz, hzx⟩ := exists_inRun g m S hn hg j (s j) x hxj
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · have e2 : (if h : i = q then h ▸ u (x % g i) else vertexShift g m i (s i) (x % g i)) =
        vertexShift g m i (s i) (x % g i) := dif_neg (by lia)
    simp only [e2]
    intro hxi
    obtain ⟨z', hz', hzx'⟩ := exists_inRun g m S hn hg i (s i) x hxi
    exact hs j i hji hi x z hz z' hz' hzx hzx'
  · simp only [dite_true]
    exact hu (x % g i) j hji x hx rfl ⟨z, hz, hzx⟩

end

end EcdCirculants
