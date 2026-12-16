import EcdCirculants.PairMap

/-!
# Pair colourings of disconnected pairs

If `g = gcd(n, p, q) > 1`, the circulant `C_n(p, q)` is `g` copies of `C_m(p/g, q/g)` with
`n = g m`: the copy of `i < g` is the coset `i + gℤ`, and `i + g z ↦ z` identifies it with `ℤ_m`.
`PairColouring.lift` colours copy `i` with its own pair colouring `F i` of `C_m(a, b)`, so the
class `2` of each copy can be placed independently.  `PairColouring.translate` moves a pair
colouring along a translation of `ℤ_n`.
-/

namespace EcdCirculants

/-- Translate a pair colouring by `t`: class `2` moves from `S` to `S + t`. -/
def PairColouring.translate {n a b : ℕ} {S : Finset (ZMod n)} (F : PairColouring n (a, b) S)
    (hab : a ≠ b) (t : ZMod n) :
    PairColouring n (a, b) (S.image (· + t)) :=
  F.transport hab hab (fun j w => F.f j (w - t)) (fun w => w - t) id (fun _ => id) _ rfl rfl
    (fun _ => Function.injective_id)
    (fun w j σ _ => by
      cases σ <;> simp only [hc, id, Bool.false_eq_true, if_false, if_true]
      congr 1; ring)
    (fun w hw => Finset.mem_image.mpr ⟨w - t, hw, by ring⟩)

section lift

variable {g m : ℕ}

/-- The copy (coset) of a vertex of `ℤ_{g m}`. -/
def liftIdx (g m : ℕ) (w : ZMod (g * m)) : ℕ := w.val % g

/-- The position of a vertex of `ℤ_{g m}` inside its copy. -/
def liftPos (g m : ℕ) (w : ZMod (g * m)) : ZMod m := ((w.val / g : ℕ) : ZMod m)

lemma val_add_mul [NeZero (g * m)] (w : ZMod (g * m)) (a : ℕ) :
    (w + ((g * a : ℕ) : ZMod (g * m))).val = (w.val + g * a) % (g * m) := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

lemma liftIdx_add [NeZero (g * m)] (w : ZMod (g * m)) (a : ℕ) :
    liftIdx g m (w + ((g * a : ℕ) : ZMod (g * m))) = liftIdx g m w := by
  unfold liftIdx
  rw [val_add_mul, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]

lemma liftPos_add [NeZero (g * m)] (hg : 0 < g) (w : ZMod (g * m)) (a : ℕ) :
    liftPos g m (w + ((g * a : ℕ) : ZMod (g * m))) = liftPos g m w + a := by
  unfold liftPos
  rw [val_add_mul, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hg, ZMod.natCast_mod]
  push_cast; ring

lemma liftIdx_sub [NeZero (g * m)] (w : ZMod (g * m)) (a : ℕ) :
    liftIdx g m (w - ((g * a : ℕ) : ZMod (g * m))) = liftIdx g m w := by
  conv_rhs => rw [show w = (w - ((g * a : ℕ) : ZMod (g * m))) + ((g * a : ℕ) : ZMod (g * m)) by
    ring]
  rw [liftIdx_add]

lemma liftPos_sub [NeZero (g * m)] (hg : 0 < g) (w : ZMod (g * m)) (a : ℕ) :
    liftPos g m (w - ((g * a : ℕ) : ZMod (g * m))) = liftPos g m w - a := by
  conv_rhs => rw [show w = (w - ((g * a : ℕ) : ZMod (g * m))) + ((g * a : ℕ) : ZMod (g * m)) by
    ring]
  rw [liftPos_add hg]; ring

lemma hc_lift [NeZero (g * m)] (hg : 0 < g) {X : Type*} (G : ℕ → ℕ → ZMod m → X)
    (w : ZMod (g * m)) (k : ℕ) (τ : Bool) :
    hc (fun j w => G (liftIdx g m w) (j / g) (liftPos g m w)) w (g * k) τ =
      hc (G (liftIdx g m w)) (liftPos g m w) k τ := by
  cases τ <;> simp only [hc, Bool.false_eq_true, if_false, if_true,
    Nat.mul_div_cancel_left _ hg, liftIdx_sub, liftPos_sub hg]

lemma exists_of_lift_jump {g a b j : ℕ} (hj : j = g * a ∨ j = g * b) :
    ∃ k, (k = a ∨ k = b) ∧ j = g * k := by
  rcases hj with h | h
  exacts [⟨a, Or.inl rfl, h⟩, ⟨b, Or.inr rfl, h⟩]

/-- `g` copies of `C_m(a, b)`, copy `i` coloured by `F i`, give a pair colouring of
`C_{g m}(g a, g b)`; class `2` lies where the position in the copy is in `S (copy)`. -/
def PairColouring.lift [NeZero (g * m)] (hg : 0 < g) {a b : ℕ}
    (S : ℕ → Finset (ZMod m)) (F : ∀ i, PairColouring m (a, b) (S i)) :
    PairColouring (g * m) (g * a, g * b)
      (Finset.univ.filter fun w => liftPos g m w ∈ S (liftIdx g m w)) where
  f := fun j w => (F (liftIdx g m w)).f (j / g) (liftPos g m w)
  partner := fun w j σ hj => by
    obtain ⟨k, hk, rfl⟩ := exists_of_lift_jump hj
    obtain ⟨k', σ', hk', hne, hcl⟩ := (F (liftIdx g m w)).partner (liftPos g m w) k σ hk
    refine ⟨g * k', σ', ?_, ?_, ?_⟩
    · rcases hk' with rfl | rfl <;> simp
    · intro he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_left hg h1) h2)
    · rw [hc_lift hg (fun i => (F i).f), hc_lift hg (fun i => (F i).f)]
      exact hcl
  distinct := fun w j j' σ σ' hj hj' hne hcl => by
    obtain ⟨k, hk, rfl⟩ := exists_of_lift_jump hj
    obtain ⟨k', hk', rfl⟩ := exists_of_lift_jump hj'
    rw [hc_lift hg (fun i => (F i).f), hc_lift hg (fun i => (F i).f)] at hcl ⊢
    refine (F (liftIdx g m w)).distinct _ k k' σ σ' hk hk' (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    rw [h1, h2]
  support := fun w j σ hj h2 => by
    obtain ⟨k, hk, rfl⟩ := exists_of_lift_jump hj
    rw [hc_lift hg (fun i => (F i).f)] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F (liftIdx g m w)).support _ k σ hk h2⟩

/-- A single avoiding translate: if `|T| |S| < m`, some `S + t` misses `T`. -/
lemma exists_translate_avoid [NeZero m] (T S : Finset (ZMod m)) (h : T.card * S.card < m) :
    ∃ t : ZMod m, ∀ z ∈ S, z + t ∉ T := by
  classical
  let B : Finset (ZMod m) := (T ×ˢ S).image fun p => p.1 - p.2
  have hB : B.card < m :=
    (Finset.card_image_le.trans (Finset.card_product _ _).le).trans_lt h
  obtain ⟨t, ht⟩ : ∃ t : ZMod m, t ∉ B := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (ZMod m))) => hcon z)
    rw [Finset.card_univ, ZMod.card] at this
    lia
  refine ⟨t, fun z hz hzt => ht ?_⟩
  exact Finset.mem_image.mpr ⟨(z + t, z), Finset.mem_product.mpr ⟨hzt, hz⟩, by ring⟩

/-- **Copies placed one by one.** Let `A ⊆ ℤ_{g m}` meet each copy in a set whose positions `T i`
satisfy `|T i| |S| < m`.  Then the `g` copies of a pair colouring of `C_m(a, b)` with class `2` in
`S` can be translated inside their copies so that the class `2` of the resulting colouring of
`C_{g m}(g a, g b)` misses `A`. -/
theorem exists_lift_avoid [NeZero m] [NeZero (g * m)] (hg : 0 < g) {a b : ℕ} (hab : a ≠ b)
    {S : Finset (ZMod m)} (F : PairColouring m (a, b) S) (A : Finset (ZMod (g * m)))
    (hA : ∀ i, ((A.filter fun w => liftIdx g m w = i).image (liftPos g m)).card * S.card < m) :
    ∃ S' : Finset (ZMod (g * m)), (∀ w ∈ A, w ∉ S') ∧
      Nonempty (PairColouring (g * m) (g * a, g * b) S') := by
  classical
  choose t ht using fun i => exists_translate_avoid _ S (hA i)
  refine ⟨_, ?_, ⟨PairColouring.lift hg (fun i => S.image (· + t i))
    (fun i => F.translate hab (t i))⟩⟩
  intro w hw hw'
  obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw').2
  refine ht (liftIdx g m w) z hz ?_
  rw [hzw]
  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩

end lift

end EcdCirculants
