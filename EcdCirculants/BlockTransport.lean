import EcdCirculants.Blocks

/-!
# Multiplying a block colouring by a unit

`nf m x` is the jump `min (x % m) (m - x % m)` that represents `± x`.  If `u` is a unit modulo `m`,
a block colouring of `C_m(J)` gives one of `C_m(J')` whenever `j ↦ nf m (u j)` maps `J'` onto `J`
(`BlockColouring.exists_scale`).
-/

namespace EcdCirculants

/-- Pull a block colouring back along a map of half-edges. -/
def BlockColouring.transport {m c : ℕ} {J J' : Finset ℕ} {S : Finset (ZMod m)}
    (F : BlockColouring m J c S) (f' : ℕ → ZMod m → Option (Fin c) × Bool) (φ : ZMod m → ZMod m)
    (κ : ℕ → ℕ) (τ : ℕ → Bool → Bool) (S' : Finset (ZMod m)) (hκ : ∀ j ∈ J', κ j ∈ J)
    (hinj : ∀ j ∈ J', ∀ j' ∈ J', κ j = κ j' → j = j') (hsurj : ∀ k ∈ J, ∃ j ∈ J', κ j = k)
    (hτ : ∀ j, Function.Injective (τ j))
    (hrel : ∀ w, ∀ j ∈ J', ∀ σ, hc f' w j σ = hc F.f (φ w) (κ j) (τ j σ))
    (hS : ∀ w, φ w ∈ S → w ∈ S') : BlockColouring m J' c S' where
  f := f'
  partner := fun w j hj σ => by
    obtain ⟨k, hk, σ₀, hne, hcl⟩ := F.partner (φ w) (κ j) (hκ j hj) (τ j σ)
    obtain ⟨j', hj', rfl⟩ := hsurj k hk
    obtain ⟨σ', rfl⟩ := (Finite.injective_iff_surjective.mp (hτ j')) σ₀
    refine ⟨j', hj', σ', fun he => hne ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      rw [h1, h2]
    · rw [hrel w j' hj' σ', hrel w j hj σ]; exact hcl
  distinct := fun w j hj j' hj' σ σ' hne hcl => by
    rw [hrel w j hj σ, hrel w j' hj' σ'] at hcl ⊢
    refine F.distinct (φ w) _ (hκ j hj) _ (hκ j' hj') _ _ (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have := hinj j hj j' hj' h1
    subst this
    rw [hτ j h2]
  support := fun w j hj σ h => by
    rw [hrel w j hj σ] at h
    exact hS w (F.support _ _ (hκ j hj) _ h)

/-- The jump that represents `± x` modulo `m`. -/
def nf (m x : ℕ) : ℕ := min (x % m) (m - x % m)

lemma nf_cast {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (x : ZMod m) = (nf m x : ℕ) ∨ (x : ZMod m) = -((nf m x : ℕ) : ZMod m) := by
  unfold nf
  have h := Nat.mod_lt x hm
  rcases min_choice (x % m) (m - x % m) with h1 | h1 <;> rw [h1]
  · left; rw [ZMod.natCast_mod]
  · right
    rw [Nat.cast_sub h.le, ZMod.natCast_mod, ZMod.natCast_self]
    ring

/-- `exists_scale`, with the position of the new last class. -/
theorem BlockColouring.exists_scale_mem {m c u : ℕ} [NeZero m] {J J' : Finset ℕ} {S : Finset (ZMod m)}
    (F : BlockColouring m J c S) (hu : Nat.Coprime u m) (hJ' : ∀ j ∈ J', 0 < j ∧ 2 * j < m)
    (hmap : ∀ k, k ∈ J ↔ ∃ j ∈ J', nf m (u * j) = k) :
    ∃ S' : Finset (ZMod m), S'.card ≤ S.card ∧ (∀ w ∈ S', (u : ZMod m) * w ∈ S) ∧
      Nonempty (BlockColouring m J' c S') := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have huv : (u : ZMod m) * (u : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one u hu
  have hcan : ∀ x y : ZMod m, (u : ZMod m) * x = u * y → x = y := fun x y h => by
    linear_combination (u : ZMod m)⁻¹ * h - (x - y) * huv
  let κ : ℕ → ℕ := fun j => nf m (u * j)
  let ε : ℕ → Bool := fun j => decide ((u : ZMod m) * j ≠ κ j)
  have hκ : ∀ j, (u : ZMod m) * j = κ j ∨ (u : ZMod m) * j = -(κ j : ZMod m) := fun j => by
    have := nf_cast hm (u * j)
    rwa [Nat.cast_mul] at this
  refine ⟨Finset.univ.filter fun w => (u : ZMod m) * w ∈ S, ?_,
    fun w hw => (Finset.mem_filter.mp hw).2, ⟨F.transport
    (fun j w => F.f (κ j) (if ε j then u * w - κ j else u * w)) (fun w => u * w) κ
    (fun j σ => xor (ε j) σ) _ (fun j hj => (hmap _).mpr ⟨j, hj, rfl⟩) ?_
    (fun k hk => (hmap k).mp hk) (fun j => ?_) ?_
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩⟩
  · exact Finset.card_le_card_of_injOn (fun w => (u : ZMod m) * w)
      (fun w hw => (Finset.mem_filter.mp hw).2) fun x _ y _ h => hcan x y h
  · intro j hj j' hj' h
    have p := hJ' j hj
    have p' := hJ' j' hj'
    have hpm : ((j : ℕ) : ZMod m) = j' ∨ ((j : ℕ) : ZMod m) = -(j' : ZMod m) := by
      have h' : (κ j : ZMod m) = κ j' := by rw [h]
      rcases hκ j with h1 | h1 <;> rcases hκ j' with h2 | h2
      · left; apply hcan; rw [h1, h2, h']
      · right; apply hcan; rw [h1, mul_neg, h2, h', neg_neg]
      · right; apply hcan; rw [h1, mul_neg, h2, h']
      · left; apply hcan; rw [h1, h2, h']
    rcases hpm with h1 | h1
    · have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rwa [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at this
    · exfalso
      have h2 : ((j + j' : ℕ) : ZMod m) = 0 := by push_cast; rw [h1]; ring
      have := Nat.le_of_dvd (by lia) ((ZMod.natCast_eq_zero_iff _ _).mp h2)
      lia
  · intro σ σ' h
    simpa using h
  · intro w j _ σ
    by_cases h : (u : ZMod m) * j = κ j
    · have hε : ε j = false := by simp [ε, h]
      cases σ
      · simp only [hc, hε, Bool.false_eq_true, if_false, Bool.xor_false, mul_sub, h]
      · simp only [hc, hε, Bool.false_eq_true, if_false, Bool.xor_true, Bool.not_false, if_true]
    · have hε : ε j = true := by simp [ε, h]
      have h' := (hκ j).resolve_left h
      cases σ
      · simp only [hc, hε, Bool.false_eq_true, if_false, if_true, Bool.xor_false, mul_sub, h']
        congr 1; ring
      · simp only [hc, hε, if_true, Bool.xor_true, Bool.not_true, Bool.false_eq_true, if_false]

/-- Multiplication by a unit `u`: `C_m(J')` is coloured like `C_m(J)` if `j ↦ nf m (u j)` maps
`J'` onto `J`. -/
theorem BlockColouring.exists_scale {m c u : ℕ} [NeZero m] {J J' : Finset ℕ} {S : Finset (ZMod m)}
    (F : BlockColouring m J c S) (hu : Nat.Coprime u m) (hJ' : ∀ j ∈ J', 0 < j ∧ 2 * j < m)
    (hmap : ∀ k, k ∈ J ↔ ∃ j ∈ J', nf m (u * j) = k) :
    ∃ S' : Finset (ZMod m), S'.card ≤ S.card ∧ Nonempty (BlockColouring m J' c S') := by
  obtain ⟨S', h1, -, h2⟩ := F.exists_scale_mem hu hJ' hmap
  exact ⟨S', h1, h2⟩

end EcdCirculants
