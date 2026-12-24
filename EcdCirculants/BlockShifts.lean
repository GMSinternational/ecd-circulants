import EcdCirculants.Lift

/-!
# Placing the last classes of several blocks by counting

Block `i` has order `m i` and index `g i`, with `n = g i * m i` and `g` nondecreasing.  Its last
class consists of `|S i|` runs of `g i` consecutive vertices.  Every block but the last is
translated as a whole (`exists_uniform_shift`), and the last one is translated in every coset
separately (`exists_coset_shift`).  `exists_block_shifts` puts the two steps together.
-/

namespace EcdCirculants

/-! ### Placement by counting -/

/-- `x < g m` lies in a block of index `z + s`: position of `x` relative to blocks of length `h`. -/
lemma block_div {g m x : ℕ} [NeZero m] {z s : ZMod m} (hx : x < g * m)
    (hz : ((x / g : ℕ) : ZMod m) - s = z) : x / g = (z + s).val := by
  have h1 : x / g < m := Nat.div_lt_of_lt_mul hx
  rw [← hz, sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt h1]

/-- A family of at most `B < m` forbidden values leaves a value free. -/
lemma exists_free {m : ℕ} [NeZero m] (B : Finset (ZMod m)) (h : B.card < m) : ∃ t, t ∉ B := by
  by_contra hcon
  push Not at hcon
  have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (ZMod m))) => hcon z)
  rw [Finset.card_univ, ZMod.card] at this
  lia

section shifts

variable {n : ℕ} (g m : ℕ → ℕ) [∀ i, NeZero (m i)] (S : ∀ i, Finset (ZMod (m i)))

/-- `x` lies in the last class of block `i`, translated by `s` in every coset. -/
def InSquare (i : ℕ) (s : ZMod (m i)) (x : ℕ) : Prop := ((x / g i : ℕ) : ZMod (m i)) - s ∈ S i

/-- One translation for a whole block: it exists if `2 (∑_{j<i} |S j|) |S i| < m i`. -/
lemma exists_uniform_shift (hn : ∀ i, n = g i * m i) (hg : ∀ i, 0 < g i) (i : ℕ)
    (hle : ∀ j < i, g j ≤ g i) (s : ∀ j, ZMod (m j))
    (h : 2 * (∑ j ∈ Finset.range i, (S j).card) * (S i).card < m i) :
    ∃ t : ZMod (m i), ∀ j < i, ∀ x < n, InSquare g m S j (s j) x → ¬ InSquare g m S i t x := by
  classical
  let q : ∀ j, ZMod (m j) → ℕ := fun j z => g j * (z + s j).val / g i
  let X : ∀ j, Finset (ZMod (m i)) := fun j =>
    (S j).biUnion fun z => {((q j z : ℕ) : ZMod (m i)), ((q j z + 1 : ℕ) : ZMod (m i))}
  let B : Finset (ZMod (m i)) := (Finset.range i).biUnion fun j =>
    ((X j) ×ˢ (S i)).image fun p => p.1 - p.2
  have hX : ∀ j, (X j).card ≤ 2 * (S j).card := fun j => by
    rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => Finset.card_le_two
  have hB : B.card < m i := by
    refine lt_of_le_of_lt ?_ h
    calc B.card ≤ ∑ j ∈ Finset.range i, (((X j) ×ˢ (S i)).image fun p => p.1 - p.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range i, 2 * (S j).card * (S i).card := by
          refine Finset.sum_le_sum fun j _ => Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          exact Nat.mul_le_mul_right _ (hX j)
      _ = 2 * (∑ j ∈ Finset.range i, (S j).card) * (S i).card := by
          rw [Finset.mul_sum, Finset.sum_mul]
  obtain ⟨t, ht⟩ := exists_free B hB
  refine ⟨t, fun j hj x hx hxj hxi => ht ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr
    ⟨(((x / g i : ℕ) : ZMod (m i)), ((x / g i : ℕ) : ZMod (m i)) - t),
      Finset.mem_product.mpr ⟨?_, hxi⟩, by ring⟩⟩
  refine Finset.mem_biUnion.mpr ⟨_, hxj, ?_⟩
  have hd := block_div (hn j ▸ hx) (rfl : ((x / g j : ℕ) : ZMod (m j)) - s j = _)
  have h1 := Nat.div_add_mod x (g j)
  have h2 := Nat.mod_lt x (hg j)
  have h3 := hle j hj
  rw [hd] at h1
  have h4 : x / g i = q j (((x / g j : ℕ) : ZMod (m j)) - s j) ∨
      x / g i = q j (((x / g j : ℕ) : ZMod (m j)) - s j) + 1 := by
    simp only [q]
    generalize g j * (((x / g j : ℕ) : ZMod (m j)) - s j + s j).val = y at h1 ⊢
    have l1 : y / g i ≤ x / g i := Nat.div_le_div_right (by lia)
    have l2 : x / g i ≤ (y + g i) / g i := Nat.div_le_div_right (by lia)
    rw [Nat.add_div_right _ (hg i)] at l2
    lia
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h4.imp (congrArg _) (congrArg _)

/-- The last block is translated in every coset separately: `(∑_{j<i} |S j|) |S i| < m i`. -/
lemma exists_coset_shift (hn : ∀ i, n = g i * m i) (hg : ∀ i, 0 < g i) (i : ℕ)
    (hle : ∀ j < i, g j ≤ g i) (s : ∀ j, ZMod (m j))
    (h : (∑ j ∈ Finset.range i, (S j).card) * (S i).card < m i) (r : ℕ) :
    ∃ t : ZMod (m i), ∀ j < i, ∀ x < n, x % g i = r →
      InSquare g m S j (s j) x → ¬ InSquare g m S i t x := by
  classical
  let q : ∀ j, ZMod (m j) → ℕ := fun j z => (g j * (z + s j).val + (g i - 1 - r)) / g i
  let B : Finset (ZMod (m i)) := (Finset.range i).biUnion fun j =>
    ((S j) ×ˢ (S i)).image fun p => ((q j p.1 : ℕ) : ZMod (m i)) - p.2
  have hB : B.card < m i := by
    refine lt_of_le_of_lt ?_ h
    refine Finset.card_biUnion_le.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      Finset.card_image_le.trans (Finset.card_product _ _).le
  obtain ⟨t, ht⟩ := exists_free B hB
  refine ⟨t, fun j hj x hx hr hxj hxi => ht ?_⟩
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr
    ⟨(((x / g j : ℕ) : ZMod (m j)) - s j, ((x / g i : ℕ) : ZMod (m i)) - t),
      Finset.mem_product.mpr ⟨hxj, hxi⟩, ?_⟩⟩
  have hd := block_div (hn j ▸ hx) (rfl : ((x / g j : ℕ) : ZMod (m j)) - s j = _)
  have h1 := Nat.div_add_mod x (g j)
  have h2 := Nat.mod_lt x (hg j)
  have h3 := hle j hj
  have h5 := Nat.div_add_mod x (g i)
  have h6 := Nat.mod_lt x (hg i)
  rw [hd] at h1
  have h4 : q j (((x / g j : ℕ) : ZMod (m j)) - s j) = x / g i := by
    simp only [q]
    generalize g j * (((x / g j : ℕ) : ZMod (m j)) - s j + s j).val = y at h1 ⊢
    rw [show y + (g i - 1 - r) = (g i - 1 - x % g j) + g i * (x / g i) by lia,
      Nat.add_mul_div_left _ _ (hg i), Nat.div_eq_of_lt (by lia), zero_add]
  simp only [h4, sub_sub_cancel]

/-- **Translations for all blocks.** Blocks `0, …, q` with `g` nondecreasing. -/
theorem exists_block_shifts (hn : ∀ i, n = g i * m i) (hg : ∀ i, 0 < g i) (q : ℕ)
    (hle : ∀ j i, j < i → i ≤ q → g j ≤ g i)
    (h : ∀ i < q, 2 * (∑ j ∈ Finset.range i, (S j).card) * (S i).card < m i)
    (hq : (∑ j ∈ Finset.range q, (S j).card) * (S q).card < m q) :
    ∃ t : ∀ i, ℕ → ZMod (m i), ∀ j i, j < i → i ≤ q → ∀ x < n,
      InSquare g m S j (t j (x % g j)) x → ¬ InSquare g m S i (t i (x % g i)) x := by
  classical
  have key : ∀ k ≤ q, ∃ s : ∀ i, ZMod (m i), ∀ j i, j < i → i < k → ∀ x < n,
      InSquare g m S j (s j) x → ¬ InSquare g m S i (s i) x := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs⟩ := ih (by lia)
      obtain ⟨t, ht⟩ := exists_uniform_shift g m S hn hg k (fun j hj => hle j k hj (by lia)) s
        (h k (by lia))
      refine ⟨Function.update s k t, fun j i hji hi x hx => ?_⟩
      rw [Function.update_of_ne (by lia : j ≠ k)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        exact hs j i hji hi x hx
      · rw [Function.update_self]
        exact ht j hji x hx
  obtain ⟨s, hs⟩ := key q le_rfl
  choose u hu using exists_coset_shift g m S hn hg q (fun j hj => hle j q hj le_rfl) s hq
  refine ⟨fun i r => if h : i = q then h ▸ u r else s i, fun j i hji hi x hx => ?_⟩
  have e1 : (if h : j = q then h ▸ u (x % g j) else s j) = s j := dif_neg (by lia)
  simp only [e1]
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · have e2 : (if h : i = q then h ▸ u (x % g i) else s i) = s i := dif_neg (by lia)
    simp only [e2]
    exact hs j i hji hi x hx
  · simp only [dite_true]
    exact hu (x % g i) j hji x hx rfl

end shifts

end EcdCirculants
