import EcdCirculants.Straight

/-!
# Moving pair colourings along symmetries of the circulant

`PairColouring.transport` pulls a pair colouring back along a map of half-edges: a vertex map
`φ`, a jump map `κ` and, for each jump, a permutation `τ j` of the two directions.  Two instances:
multiplication by a unit (`PairColouring.scale`) and replacing the first jump `a` by `-a`
(`PairColouring.negFst`).
-/

namespace EcdCirculants

variable {n : ℕ}

/-- Pull a pair colouring back along a map of half-edges. -/
def PairColouring.transport {a b a' b' : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S)
    (hab : a ≠ b) (hab' : a' ≠ b') (f' : ℕ → ZMod n → Fin 3 × Bool) (φ : ZMod n → ZMod n)
    (κ : ℕ → ℕ) (τ : ℕ → Bool → Bool) (S' : Finset (ZMod n))
    (hκa : κ a' = a) (hκb : κ b' = b) (hτ : ∀ j, Function.Injective (τ j))
    (hrel : ∀ w j σ, (j = a' ∨ j = b') → hc f' w j σ = hc F.f (φ w) (κ j) (τ j σ))
    (hS : ∀ w, φ w ∈ S → w ∈ S') :
    PairColouring n (a', b') S' where
  f := f'
  partner := fun w j σ hj => by
    have hκj : κ j = a ∨ κ j = b := by rcases hj with rfl | rfl <;> simp [hκa, hκb]
    obtain ⟨j0, σ0, hj0, hne, hcl⟩ := F.partner (φ w) (κ j) (τ j σ) hκj
    have hsurj : ∀ k, Function.Surjective (τ k) := fun k =>
      Finite.injective_iff_surjective.mp (hτ k)
    let j' := if j0 = a then a' else b'
    have hj' : j' = a' ∨ j' = b' := by by_cases h : j0 = a <;> simp [j', h]
    have hκj' : κ j' = j0 := by
      by_cases h : j0 = a
      · simp [j', h, hκa]
      · simp only [j', if_neg h, hκb]; rcases hj0 with h0 | h0 <;> simp_all
    obtain ⟨σ', hσ'⟩ := hsurj j' σ0
    refine ⟨j', σ', hj', fun he => hne ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [hκj', hσ']
    · rw [hrel w j' σ' hj', hrel w j σ hj, hκj', hσ']
      exact hcl
  distinct := fun w j j' σ σ' hj hj' hne hcl => by
    rw [hrel w j σ hj, hrel w j' σ' hj'] at hcl ⊢
    have hκj : κ j = a ∨ κ j = b := by rcases hj with rfl | rfl <;> simp [hκa, hκb]
    have hκj' : κ j' = a ∨ κ j' = b := by rcases hj' with rfl | rfl <;> simp [hκa, hκb]
    refine F.distinct (φ w) (κ j) (κ j') (τ j σ) (τ j' σ') hκj hκj' (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hjj : j = j' := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
    subst hjj
    rw [hτ j h2]
  support := fun w j σ hj h2 => by
    rw [hrel w j σ hj] at h2
    have hκj : κ j = a ∨ κ j = b := by rcases hj with rfl | rfl <;> simp [hκa, hκb]
    exact hS w (F.support (φ w) (κ j) (τ j σ) hκj h2)

/-- Multiplication by a unit `u`: from `(a, b)` to any `(a', b')` with `a' = u a`, `b' = u b`
in `ZMod n`. -/
def PairColouring.scale {a b a' b' : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S)
    (hab : a ≠ b) (hab' : a' ≠ b') (u : (ZMod n)ˣ) (ha : ((a' : ℕ) : ZMod n) = u * a)
    (hb : ((b' : ℕ) : ZMod n) = u * b) :
    PairColouring n (a', b') (S.image (fun x => (u : ZMod n) * x)) := by
  classical
  refine F.transport hab hab' (fun j w => F.f (if j = a' then a else b) ((u⁻¹ : (ZMod n)ˣ) * w))
    (fun w => (u⁻¹ : (ZMod n)ˣ) * w) (fun j => if j = a' then a else b) (fun _ => id) _
    (by simp) (by simp [Ne.symm hab']) (fun _ => Function.injective_id) ?_ ?_
  · have hinv : ∀ x : ZMod n, ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * (u * x) = x := by
      intro x; rw [← mul_assoc, Units.inv_mul, one_mul]
    rintro w j σ (rfl | rfl) <;> cases σ <;> simp [hc, Ne.symm hab', mul_sub, ha, hb, hinv]
  · intro w hw
    refine Finset.mem_image.mpr ⟨_, hw, ?_⟩
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- Replacing the first jump `a` by `a'` with `a' = -a`: the two directions of that jump swap. -/
def PairColouring.negFst {a b a' : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S)
    (hab : a ≠ b) (hab' : a' ≠ b) (ha : ((a' : ℕ) : ZMod n) = -(a : ZMod n)) :
    PairColouring n (a', b) S := by
  classical
  refine F.transport hab hab'
    (fun j w => if j = a' then F.f a (w - (a : ℕ)) else F.f b w) id
    (fun j => if j = a' then a else b) (fun j σ => if j = a' then !σ else σ) S
    (by simp) (by simp [Ne.symm hab']) ?_ ?_ (fun _ h => h)
  · intro j
    by_cases h : j = a'
    · simp only [h, if_true]; exact fun x y hxy => by simpa using hxy
    · simp only [h, if_false]; exact Function.injective_id
  · rintro w j σ (rfl | rfl) <;> cases σ <;> simp [hc, Ne.symm hab', ha]
end EcdCirculants
