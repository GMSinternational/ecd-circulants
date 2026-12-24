import EcdCirculants.Lift

/-!
# Merging blocks of jumps for general `r`

`BlockColouring n J c S` is a local colouring of `C_n(J)` with `c` ordinary classes and one last
class (`none`) that only occurs at vertices of `S`.  A `PairColouring` is the case `|J| = c = 2`.

* `BlockColouring.exists_placed`: colour each of the `g` cosets by a translated copy.
* `ecdIndexEq_of_blocks`: blocks whose last classes do not meet are merged into one colouring.

The translations are chosen in `BlockShifts.lean`, and the theorem is in `BlockMain.lean`.
-/

namespace EcdCirculants

open SimpleGraph

/-- A local colouring of `C_n(J)` with classes `some 0, …, some (c - 1)` and a last class `none`,
which only occurs at vertices of `S`. -/
structure BlockColouring (n : ℕ) (J : Finset ℕ) (c : ℕ) (S : Finset (ZMod n)) where
  /-- The colour (class and bit) of the forward edge of each jump. -/
  f : ℕ → ZMod n → Option (Fin c) × Bool
  partner : ∀ w, ∀ j ∈ J, ∀ σ, ∃ j' ∈ J, ∃ σ', (j', σ') ≠ (j, σ) ∧
    (hc f w j' σ').1 = (hc f w j σ).1
  distinct : ∀ w, ∀ j ∈ J, ∀ j' ∈ J, ∀ σ σ', (j, σ) ≠ (j', σ') →
    (hc f w j σ).1 = (hc f w j' σ').1 → (hc f w j σ).2 ≠ (hc f w j' σ').2
  support : ∀ w, ∀ j ∈ J, ∀ σ, (hc f w j σ).1 = none → w ∈ S

/-- The class `2` of a pair colouring becomes the last class. -/
def lastClass (x : Fin 3) : Option (Fin 2) := if x = 0 then some 0 else if x = 1 then some 1 else none

lemma lastClass_injective : Function.Injective lastClass := by decide

/-- A pair colouring is a block colouring with two jumps. -/
def PairColouring.toBlock {n a b : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S) :
    BlockColouring n {a, b} 2 S where
  f := fun j w => (lastClass (F.f j w).1, (F.f j w).2)
  partner := fun w j hj σ => by
    obtain ⟨j', σ', hj', hne, h⟩ := F.partner w j σ (by simpa using hj)
    refine ⟨j', by simpa using hj', σ', hne, ?_⟩
    cases σ <;> cases σ' <;> exact congrArg lastClass h
  distinct := fun w j hj j' hj' σ σ' hne h => by
    have := F.distinct w j j' σ σ' (by simpa using hj) (by simpa using hj') hne
    cases σ <;> cases σ' <;> exact this (lastClass_injective h)
  support := fun w j hj σ h => by
    refine F.support w j σ (by simpa using hj) ?_
    have h2 : lastClass 2 = none := by decide
    cases σ <;> exact lastClass_injective (Eq.trans h h2.symm)

/-- Copies of a block colouring of `C_m(K)`, copy `i` translated by `t i`, on `ℤ_n`, `n = g m`. -/
theorem BlockColouring.exists_placed {n g m c : ℕ} [NeZero n] (h : n = g * m) {K : Finset ℕ}
    {S : Finset (ZMod m)} (F : BlockColouring m K c S) (t : ℕ → ZMod m) :
    Nonempty (BlockColouring n (K.image (g * ·)) c
      (Finset.univ.filter fun w : ZMod n =>
        ((w.val / g : ℕ) : ZMod m) - t (w.val % g) ∈ S)) := by
  classical
  subst h
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => NeZero.ne (g * m) (by simp [h0])
  let G : ℕ → ℕ → ZMod m → Option (Fin c) × Bool := fun i j z => F.f j (z - t i)
  have key : ∀ (w : ZMod (g * m)) (k : ℕ) (σ : Bool),
      hc (fun j w => G (liftIdx g m w) (j / g) (liftPos g m w)) w (g * k) σ =
        hc F.f (liftPos g m w - t (liftIdx g m w)) k σ := by
    intro w k σ
    rw [hc_lift hg G]
    cases σ
    · simp only [hc, G, Bool.false_eq_true, if_false]
      rw [sub_right_comm]
    · simp only [hc, G, if_true]
  refine ⟨⟨fun j w => G (liftIdx g m w) (j / g) (liftPos g m w), ?_, ?_, ?_⟩⟩
  · intro w j hj σ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k', hk', σ', hne, hcl⟩ :=
      F.partner (liftPos g m w - t (liftIdx g m w)) k hk σ
    refine ⟨g * k', Finset.mem_image_of_mem _ hk', σ', fun he => hne ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hg h1) h2
    · simp only [key]; exact hcl
  · intro w j hj j' hj' σ σ' hne hcl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hj'
    simp only [key] at hcl ⊢
    refine F.distinct _ k hk k' hk' σ σ' (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1, h2]
  · intro w j hj σ h2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [key] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.support _ k hk σ h2⟩

/-- **Merging blocks.** Let the jumps of `C_n(J)` be the disjoint union of blocks `K i` with
`|K i| = c i`, each with a block colouring. If the sets that carry the last classes are pairwise
disjoint, the ecd index is `|J| + 1`.

**組の合併。** `C_n(J)` のジャンプが、互いに交わらない組 `K i`（`|K i| = c i`）に分かれ、各組に
`c i` 個の類と最後の類による局所的な彩色があるとする。最後の類の台がどの2つも交わらなければ、
ecd 指数は `|J| + 1` である。 -/
theorem ecdIndexEq_of_blocks {n p : ℕ} [NeZero n] (K : Fin p → Finset ℕ) (c : Fin p → ℕ)
    (S : Fin p → Finset (ZMod n)) (F : ∀ i, BlockColouring n (K i) (c i) (S i))
    (hc' : ∀ i, (K i).card = c i) (hK : ∀ i i', i ≠ i' → Disjoint (K i) (K i'))
    (hJ : GoodJumps n (Finset.univ.biUnion K)) (hne : (Finset.univ.biUnion K).Nonempty)
    (hdisj : ∀ i i', i ≠ i' → Disjoint (S i) (S i')) :
    EcdIndexEq (C n (Finset.univ.biUnion K)) ((Finset.univ.biUnion K).card + 1) := by
  classical
  set J := Finset.univ.biUnion K with hJdef
  have hcard : Fintype.card (Option (Σ i, Fin (c i))) = J.card + 1 := by
    rw [Fintype.card_option, Fintype.card_sigma, hJdef,
      Finset.card_biUnion fun i _ i' _ h => hK i i' h]
    simp [hc']
  let e : Option (Σ i, Fin (c i)) ≃ Fin (J.card + 1) := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ j ∈ J, ∃ i, j ∈ K i := fun j hj => by simpa [hJdef] using hj
  obtain ⟨j₀, hj₀⟩ := hne
  let bl : ℕ → Fin p := fun j => if h : ∃ i, j ∈ K i then h.choose else (hmem j₀ hj₀).choose
  have hbl : ∀ i, ∀ j ∈ K i, bl j = i := by
    intro i j hj
    have h : ∃ i, j ∈ K i := ⟨i, hj⟩
    simp only [bl, dif_pos h]
    by_contra hne
    exact Finset.disjoint_left.mp (hK _ _ hne) h.choose_spec hj
  let cm : ∀ i, Option (Fin (c i)) → Option (Σ i, Fin (c i)) := fun i =>
    Option.map fun x => ⟨i, x⟩
  have hcm : ∀ i, Function.Injective (cm i) := fun i =>
    Option.map_injective fun x y h => by simpa using h
  let g : ℕ → ZMod n → Fin (J.card + 1) × Bool := fun j v =>
    (e (cm (bl j) ((F (bl j)).f j v).1), ((F (bl j)).f j v).2)
  have hg : ∀ i, ∀ j ∈ K i, ∀ v σ,
      hc g v j σ = (e (cm i (hc (F i).f v j σ).1), (hc (F i).f v j σ).2) := by
    intro i j hj v σ
    have := hbl i j hj
    subst this
    cases σ <;> rfl
  refine ecdIndexEq_of_local hJ ⟨j₀, hj₀⟩ g ?_ ?_
  · rintro v ⟨⟨j, hj⟩, σ⟩
    obtain ⟨i, hi⟩ := hmem j hj
    obtain ⟨j', hj', σ', hne, hcl⟩ := (F i).partner v j hi σ
    refine ⟨(⟨j', Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj'⟩⟩, σ'), ?_, ?_⟩
    · intro he
      apply hne
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
      rw [he.1, he.2]
    · rw [hcol_eq_hc, hcol_eq_hc]
      simp only
      rw [hg i _ hj', hg i _ hi]
      simp only
      rw [hcl]
  · rintro v ⟨⟨j, hj⟩, σ⟩ ⟨⟨j', hj'⟩, σ'⟩ hne hcl
    obtain ⟨i, hi⟩ := hmem j hj
    obtain ⟨i', hi'⟩ := hmem j' hj'
    rw [hcol_eq_hc, hcol_eq_hc] at hcl ⊢
    simp only at hcl ⊢
    rw [hg i _ hi, hg i' _ hi'] at hcl ⊢
    simp only at hcl ⊢
    have hcl := e.injective hcl
    by_cases hii : i = i'
    · subst hii
      refine (F i).distinct v j hi j' hi' σ σ' (fun he => hne ?_) (hcm i hcl)
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      subst h1; subst h2; rfl
    · exfalso
      have hA := (F i).support v j hi σ
      have hB := (F i').support v j' hi' σ'
      generalize (hc (F i).f v j σ).1 = x at hcl hA
      generalize (hc (F i').f v j' σ').1 = y at hcl hB
      cases x with
      | none =>
        cases y with
        | none => exact Finset.disjoint_left.mp (hdisj i i' hii) (hA rfl) (hB rfl)
        | some y => simp [cm] at hcl
      | some x =>
        cases y with
        | none => simp [cm] at hcl
        | some y =>
          simp only [cm, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hcl
          exact hii hcl.1

end EcdCirculants
