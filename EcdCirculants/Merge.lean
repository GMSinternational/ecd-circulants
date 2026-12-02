import EcdCirculants.Circulant
import Mathlib.Tactic.FinCases

/-!
# Rotation merging (Lemma 21 of Diko–Mazák)

Split the `2r` jumps of `C_n(J)` into `r` pairs.  Suppose each pair `{a_i, b_i}` carries a local
3-colouring of `C_n(a_i, b_i)` (classes `0, 1, 2`) whose class `2` only occurs at vertices of a set
`S_i`, and suppose translates `t_i + S_i` are pairwise disjoint.  Then the classes `0, 1` of pair
`i` become classes `2i, 2i + 1`, the translated classes `2` are merged into one class `2r`, and the
result is a local `(2r + 1)`-colouring of `C_n(J)`.  Hence `C_n(J)` has ecd index `2r + 1`.
-/

namespace EcdCirculants

open SimpleGraph

/-- Colour seen at `w` along jump `j` in direction `σ`, for a forward colouring `f`. -/
def hc {n : ℕ} {α : Type*} (f : ℕ → ZMod n → α) (w : ZMod n) (j : ℕ) (σ : Bool) : α :=
  if σ then f j w else f j (w - (j : ℕ))

/-- A local 3-colouring of the 4-regular circulant on the pair `p = (a, b)`, with class `2`
supported in `S`. -/
structure PairColouring (n : ℕ) (p : ℕ × ℕ) (S : Finset (ZMod n)) where
  f : ℕ → ZMod n → Fin 3 × Bool
  partner : ∀ w (j : ℕ) (σ : Bool), (j = p.1 ∨ j = p.2) →
    ∃ j' σ', (j' = p.1 ∨ j' = p.2) ∧ (j', σ') ≠ (j, σ) ∧ (hc f w j' σ').1 = (hc f w j σ).1
  distinct : ∀ w (j j' : ℕ) (σ σ' : Bool), (j = p.1 ∨ j = p.2) → (j' = p.1 ∨ j' = p.2) →
    (j, σ) ≠ (j', σ') → (hc f w j σ).1 = (hc f w j' σ').1 → (hc f w j σ).2 ≠ (hc f w j' σ').2
  support : ∀ w (j : ℕ) (σ : Bool), (j = p.1 ∨ j = p.2) → (hc f w j σ).1 = 2 → w ∈ S

lemma hcol_eq_hc {n : ℕ} {J : Finset ℕ} {α : Type*} (g : ℕ → ZMod n → α) (v : ZMod n)
    (h : HalfEdge J) : hcol g v h = hc g v h.1 h.2 := rfl

/-- **Rotation merging.** -/
theorem ecdIndexEq_merge {n r : ℕ} [NeZero n] (hr : 1 ≤ r) (P : Fin r → ℕ × ℕ)
    (S : Fin r → Finset (ZMod n)) (F : ∀ i, PairColouring n (P i) (S i)) (t : Fin r → ZMod n)
    (hinj : Function.Injective (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))
    (hJ : GoodJumps n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)))
    (hdisj : ∀ i i' : Fin r, i ≠ i' → ∀ v : ZMod n, v - t i ∈ S i → v - t i' ∉ S i') :
    EcdIndexEq (C n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))) (2 * r + 1) := by
  classical
  set jmp : Fin r × Bool → ℕ := fun x => if x.2 then (P x.1).1 else (P x.1).2 with hjmp
  set J := Finset.univ.image jmp with hJdef
  have hcard : J.card = 2 * r := by
    rw [hJdef, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]; ring
  suffices H : EcdIndexEq (C n J) (J.card + 1) by rwa [hcard] at H
  -- the pair of a jump
  have hmemJ : ∀ j ∈ J, ∃ x, jmp x = j := by
    intro j hj; rw [hJdef, Finset.mem_image] at hj; obtain ⟨x, -, hx⟩ := hj; exact ⟨x, hx⟩
  let pr : ℕ → Fin r := fun j => if hj : j ∈ J then (Classical.choose (hmemJ j hj)).1 else ⟨0, hr⟩
  have hpr : ∀ x, pr (jmp x) = x.1 := by
    intro x
    have hj : jmp x ∈ J := by rw [hJdef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    simp only [pr, dif_pos hj]
    rw [hinj (Classical.choose_spec (hmemJ _ hj))]
  have hinpair : ∀ x, jmp x = (P x.1).1 ∨ jmp x = (P x.1).2 := by
    rintro ⟨i, b⟩; cases b <;> simp [hjmp]
  -- the merged colouring
  have hK : J.card + 1 = 2 * r + 1 := by rw [hcard]
  let cm : Fin r → Fin 3 → Fin (J.card + 1) := fun i c =>
    if c.val = 0 then ⟨2 * i.val, by lia⟩ else if c.val = 1 then ⟨2 * i.val + 1, by lia⟩
    else ⟨2 * r, by lia⟩
  have cm_val : ∀ i c, (cm i c).val = if c.val = 0 then 2 * i.val else if c.val = 1 then
      2 * i.val + 1 else 2 * r := by
    intro i c; simp only [cm]; split_ifs <;> rfl
  let g : ℕ → ZMod n → Fin (J.card + 1) × Bool := fun j v =>
    let i := pr j
    (cm i ((F i).f j (v - t i)).1, ((F i).f j (v - t i)).2)
  have hg : ∀ v (x : Fin r × Bool) (σ : Bool),
      hc g v (jmp x) σ = (cm x.1 (hc (F x.1).f (v - t x.1) (jmp x) σ).1,
        (hc (F x.1).f (v - t x.1) (jmp x) σ).2) := by
    intro v x σ
    cases σ
    · simp only [hc, g, Bool.false_eq_true, ↓reduceIte]
      rw [hpr x, sub_right_comm]
    · simp only [hc, g, ↓reduceIte]
      rw [hpr x]
  -- every half-edge comes from some `x`
  have hhe : ∀ h : HalfEdge J, ∃ x, jmp x = h.1.1 := fun h => hmemJ _ h.1.2
  have hval_lt : ∀ i : Fin r, ∀ c : Fin 3, c.val ≠ 2 → (cm i c).val < 2 * r := by
    intro i c hc2; rw [cm_val]; have := i.2; have := c.2; split_ifs <;> lia
  refine ecdIndexEq_of_local hJ ?_ g ?_ ?_
  · rw [← Finset.card_pos, hcard]; lia
  · rintro v ⟨⟨j, hj⟩, σ⟩
    obtain ⟨x, rfl⟩ := hmemJ j hj
    obtain ⟨j', σ', hj', hne, hcl⟩ := (F x.1).partner (v - t x.1) (jmp x) σ (hinpair x)
    -- `j'` is `jmp (x.1, b)` for some `b`
    have : ∃ b, jmp (x.1, b) = j' := by
      rcases hj' with rfl | rfl
      · exact ⟨true, by simp [hjmp]⟩
      · exact ⟨false, by simp [hjmp]⟩
    obtain ⟨b, hb⟩ := this
    have hjJ : j' ∈ J := by
      rw [← hb, hJdef]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨(⟨j', hjJ⟩, σ'), ?_, ?_⟩
    · intro heq
      apply hne
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at heq
      rw [heq.1, heq.2]
    · rw [hcol_eq_hc, hcol_eq_hc]
      simp only
      rw [← hb, hg, hg, hb]
      simp only
      rw [hcl]
  · rintro v ⟨⟨j, hj⟩, σ⟩ ⟨⟨j', hj'⟩, σ'⟩ hne hcl
    obtain ⟨x, rfl⟩ := hmemJ j hj
    obtain ⟨x', rfl⟩ := hmemJ j' hj'
    rw [hcol_eq_hc, hcol_eq_hc] at hcl ⊢
    simp only at hcl ⊢
    rw [hg, hg] at hcl ⊢
    simp only at hcl ⊢
    by_cases hii : x.1 = x'.1
    · -- same pair
      have hx' : (hc (F x.1).f (v - t x.1) (jmp x') σ') =
          (hc (F x'.1).f (v - t x'.1) (jmp x') σ') := by rw [hii]
      have hcl' : (hc (F x.1).f (v - t x.1) (jmp x) σ).1 =
          (hc (F x.1).f (v - t x.1) (jmp x') σ').1 := by
        have h1 := congrArg Fin.val hcl
        rw [cm_val, cm_val, hii] at h1
        rw [← hx'] at h1
        apply Fin.ext
        have := (hc (F x.1).f (v - t x.1) (jmp x) σ).1.2
        have := (hc (F x.1).f (v - t x.1) (jmp x') σ').1.2
        split_ifs at h1 <;> lia
      rw [← hx']
      have hjx' : jmp x' = (P x.1).1 ∨ jmp x' = (P x.1).2 := by rw [hii]; exact hinpair x'
      refine (F x.1).distinct _ _ _ σ σ' (hinpair x) hjx' ?_ hcl'
      intro heq
      apply hne
      simp only [Prod.mk.injEq] at heq
      simp only [Prod.mk.injEq, Subtype.mk.injEq, heq]
    · -- different pairs: only the merged class can coincide
      exfalso
      have h1 := congrArg Fin.val hcl
      rw [cm_val, cm_val] at h1
      have hi := x.1.2
      have hi' := x'.1.2
      have hne' : x.1.val ≠ x'.1.val := fun h => hii (Fin.ext h)
      have hA := (F x.1).support (v - t x.1) (jmp x) σ (hinpair x)
      have hB := (F x'.1).support (v - t x'.1) (jmp x') σ' (hinpair x')
      generalize (hc (F x.1).f (v - t x.1) (jmp x) σ).1 = cA at h1 hA
      generalize (hc (F x'.1).f (v - t x'.1) (jmp x') σ').1 = cB at h1 hB
      have h2 : cA = 2 ∧ cB = 2 := by
        fin_cases cA <;> fin_cases cB <;> simp at h1 ⊢ <;> lia
      exact hdisj x.1 x'.1 hii v (hA h2.1) (hB h2.2)


/-- **Disjoint translates.** Finitely many sets of size at most `c` in `ZMod n` have pairwise
disjoint translates as soon as `c² (r - 1) < n`. -/
theorem exists_disjoint_translates {n r c : ℕ} [NeZero n] (S : Fin r → Finset (ZMod n))
    (hS : ∀ i, (S i).card ≤ c) (hn : c * c * (r - 1) < n) :
    ∃ t : Fin r → ZMod n, ∀ i i' : Fin r, i ≠ i' → ∀ v : ZMod n, v - t i ∈ S i → v - t i' ∉ S i' := by
  classical
  let S' : ℕ → Finset (ZMod n) := fun k => if h : k < r then S ⟨k, h⟩ else ∅
  have hS' : ∀ k, (S' k).card ≤ c := by
    intro k; simp only [S']; split_ifs
    · exact hS _
    · simp
  -- greedy construction for the first `k` indices
  have key : ∀ k ≤ r, ∃ t : ℕ → ZMod n, ∀ i < k, ∀ i' < k, i ≠ i' →
      ∀ v : ZMod n, v - t i ∈ S' i → v - t i' ∉ S' i' := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih (by lia)
      let B : Finset (ZMod n) := (Finset.range k).biUnion fun i =>
        ((S' i) ×ˢ (S' k)).image fun p => p.1 + t i - p.2
      have hB : B.card < n := by
        calc B.card ≤ ∑ i ∈ Finset.range k, (((S' i) ×ˢ (S' k)).image fun p => p.1 + t i - p.2).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.range k, c * c := by
              apply Finset.sum_le_sum
              intro i _
              refine Finset.card_image_le.trans ?_
              rw [Finset.card_product]
              exact Nat.mul_le_mul (hS' i) (hS' k)
          _ = k * (c * c) := by simp
          _ < n := by
              have : k ≤ r - 1 := by lia
              calc k * (c * c) ≤ (r - 1) * (c * c) := Nat.mul_le_mul_right _ this
                _ = c * c * (r - 1) := by ring
                _ < n := hn
      have : ∃ z : ZMod n, z ∉ B := by
        by_contra hcon
        push Not at hcon
        have : (Finset.univ : Finset (ZMod n)) ⊆ B := fun z _ => hcon z
        have := Finset.card_le_card this
        rw [Finset.card_univ, ZMod.card] at this
        lia
      obtain ⟨z, hz⟩ := this
      refine ⟨fun j => if j = k then z else t j, ?_⟩
      intro i hi i' hi' hne v hv hv'
      by_cases hik : i = k
      · subst hik
        have hi'k : i' ≠ i := Ne.symm hne
        simp only [hi'k, ↓reduceIte] at hv hv'
        apply hz
        simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product]
        exact ⟨i', by lia, ⟨v - t i', v - z⟩, ⟨hv', hv⟩, by ring⟩
      by_cases hi'k : i' = k
      · subst hi'k
        simp only [hik, ↓reduceIte] at hv hv'
        apply hz
        simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product]
        exact ⟨i, by lia, ⟨v - t i, v - z⟩, ⟨hv, hv'⟩, by ring⟩
      simp only [hik, hi'k, ↓reduceIte] at hv hv'
      exact ht i (by lia) i' (by lia) hne v hv hv'
  obtain ⟨t, ht⟩ := key r le_rfl
  refine ⟨fun i => t i, fun i i' hne v hv hv' => ?_⟩
  have e1 : S' i = S i := by simp [S', i.2]
  have e2 : S' i' = S i' := by simp [S', i'.2]
  exact ht i i.2 i' i'.2 (fun h => hne (Fin.ext h)) v (e1 ▸ hv) (e2 ▸ hv')

end EcdCirculants
