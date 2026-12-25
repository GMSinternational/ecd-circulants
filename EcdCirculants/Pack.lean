import EcdCirculants.BlockPair

/-!
# Placing the 4-cycles of two pairs by first fit

`n = q m`.  Two pairs of jumps need one 4-cycle in every coset of the subgroups that they generate.
`packOK` places them one after another, always at the first position where no vertex is used twice
and every residue class modulo `q` keeps at most `(m - 1) / 4` vertices.  If it succeeds, a third
block in the subgroup of order `m` can be added (`exists_pack`, `ecdIndexEq_of_pack`).  The used
vertices are kept as a bit mask, and the numbers of vertices in the residue classes as the digits
of a number in base 256, so that the kernel can run `packOK` quickly.
-/

namespace EcdCirculants

/-! ### The procedure -/

/-- `f x`; the kernel evaluates `x` first. -/
def ev {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) fun k => f (Nat.succ k)

/-- Add 1 to digit `r` of `C` in base 256 if this digit is less than `D`, and go on with `k`. -/
def addC (D r C : ℕ) (k : ℕ → Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  ev (Nat.mul 8 r) fun s =>
    cond (Nat.ble D (Nat.land (Nat.shiftRight C s) 255)) none (ev (Nat.add C (Nat.shiftLeft 1 s)) k)

/-- The mask of four vertices. -/
def mask4 (p₁ p₂ p₃ p₄ : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft 1 p₁) (Nat.shiftLeft 1 p₂))
    (Nat.lor (Nat.shiftLeft 1 p₃) (Nat.shiftLeft 1 p₄))

/-- Use four vertices, if none of them is used and the residue classes have room. -/
def put4 (q D p₁ p₂ p₃ p₄ o C : ℕ) : Option (ℕ × ℕ) :=
  ev (mask4 p₁ p₂ p₃ p₄) fun s =>
    cond (Nat.beq (Nat.land o s) 0)
      (addC D (Nat.mod p₁ q) C fun C => addC D (Nat.mod p₂ q) C fun C =>
        addC D (Nat.mod p₃ q) C fun C => addC D (Nat.mod p₄ q) C fun C => some (Nat.lor o s, C))
      none

/-- Use the 4-cycle `x, x + a, x + a + b, x + b`. -/
def putSq (n q D a b x o C : ℕ) : Option (ℕ × ℕ) :=
  ev (Nat.mod x n) fun p₁ => ev (Nat.mod (Nat.add x a) n) fun p₂ =>
    ev (Nat.mod (Nat.add x (Nat.add a b)) n) fun p₃ => ev (Nat.mod (Nat.add x b) n) fun p₄ =>
      put4 q D p₁ p₂ p₃ p₄ o C

/-- The first of the positions `x, x + h, …` where the 4-cycle can be placed. -/
def findSq (n q D h a b o C : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | k + 1, x => ev x fun x =>
    match putSq n q D a b x o C with
    | some st => some st
    | none => findSq n q D h a b o C k (Nat.add x h)

/-- One 4-cycle in each of the cosets of `0, …, v - 1`; `k` is the number of positions. -/
def placeAll (n q D h a b k : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, o, C => some (o, C)
  | v + 1, o, C =>
    match findSq n q D h a b o C k v with
    | none => none
    | some st => ev st.1 fun o => ev st.2 fun C => placeAll n q D h a b k v o C

/-- The 4-cycles of the pairs `a, b` and `c, d` can be placed by first fit. -/
def packOK (n q m a b c d : ℕ) : Bool :=
  ev q fun q => ev a fun a => ev b fun b => ev c fun c => ev d fun d =>
    ev (Nat.min (Nat.div (Nat.sub m 1) 4) 255) fun D =>
      ev (Nat.gcd (Nat.gcd n a) b) fun h => ev (Nat.gcd (Nat.gcd n c) d) fun h' =>
        ev (Nat.div n h) fun k => ev (Nat.div n h') fun k' =>
          match placeAll n q D h a b k h 0 0 with
          | none => false
          | some st => (placeAll n q D h' c d k' h' st.1 st.2).isSome

/-! ### Correctness -/

lemma ev_eq {α : Type} (x : ℕ) (f : ℕ → α) : ev x f = f x := by cases x <;> rfl

/-- Digit `r` of `C` in base 256. -/
def dg (C r : ℕ) : ℕ := C / 256 ^ r % 256

lemma dg_eq (C r : ℕ) : Nat.land (Nat.shiftRight C (Nat.mul 8 r)) 255 = dg C r := by
  change (C >>> (8 * r)) &&& 255 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, show (255 : ℕ) = 2 ^ 8 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

lemma dg_add {C r : ℕ} (h : dg C r < 255) (s : ℕ) :
    dg (C + 256 ^ r) s = dg C s + if s = r then 1 else 0 := by
  unfold dg at h ⊢
  rcases Nat.lt_trichotomy s r with hs | rfl | hs
  · obtain ⟨d, rfl⟩ : ∃ d, r = s + (d + 1) := ⟨r - s - 1, by lia⟩
    rw [if_neg (by lia), add_zero, pow_add, Nat.add_mul_div_left _ _ (by positivity), pow_succ,
      Nat.add_mul_mod_self_right]
  · rw [if_pos rfl, Nat.add_div_right _ (by positivity)]
    lia
  · obtain ⟨d, rfl⟩ : ∃ d, s = r + (d + 1) := ⟨s - r - 1, by lia⟩
    rw [if_neg (by lia), add_zero, pow_add, pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_div_right _ (by positivity)]
    congr 2
    lia

lemma addC_spec {D r C : ℕ} {k : ℕ → Option (ℕ × ℕ)} {z : ℕ × ℕ} (hD : D ≤ 255)
    (h : addC D r C k = some z) : ∃ C', k C' = some z ∧ dg C r < D ∧
      ∀ s, dg C' s = dg C s + if s = r then 1 else 0 := by
  unfold addC at h
  rw [ev_eq, ev_eq, dg_eq] at h
  cases hb : Nat.ble D (dg C r) with
  | true => rw [hb] at h; exact absurd h (by simp)
  | false =>
    rw [hb] at h
    have hlt : dg C r < D := by
      by_contra hge
      rw [Nat.ble_eq_true_of_le (not_lt.mp hge)] at hb
      exact absurd hb (by simp)
    refine ⟨_, h, hlt, fun s => ?_⟩
    have e : Nat.add C (Nat.shiftLeft 1 (Nat.mul 8 r)) = C + 256 ^ r := by
      change C + 1 <<< (8 * r) = _
      rw [Nat.one_shiftLeft, pow_mul]; norm_num
    rw [e]
    exact dg_add (by lia) s

/-- The state `(o, C)` accounts for the vertices in `P`. -/
def Accounts (q D o C : ℕ) (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, o.testBit p = true) ∧
    ∀ r, (P.filter fun p => p % q = r).card ≤ dg C r ∧ dg C r ≤ D

lemma accounts_zero (q D : ℕ) : Accounts q D 0 0 ∅ := ⟨by simp, fun r => by simp [dg]⟩

lemma testBit_mask4 (p₁ p₂ p₃ p₄ x : ℕ) :
    (mask4 p₁ p₂ p₃ p₄).testBit x = true ↔ x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄ := by
  change ((1 <<< p₁ ||| 1 <<< p₂) ||| (1 <<< p₃ ||| 1 <<< p₄)).testBit x = true ↔ _
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, eq_comm (a := x), or_assoc]

lemma card_filter_insert_le (q p r : ℕ) (P : Finset ℕ) :
    ((insert p P).filter fun x => x % q = r).card ≤
      (P.filter fun x => x % q = r).card + if r = p % q then 1 else 0 := by
  rw [Finset.filter_insert]
  by_cases h : p % q = r
  · rw [if_pos h, if_pos h.symm]; exact Finset.card_insert_le _ _
  · rw [if_neg h, if_neg (Ne.symm h), add_zero]

lemma put4_spec {q D p₁ p₂ p₃ p₄ o C : ℕ} {z : ℕ × ℕ} {P : Finset ℕ} (hD : D ≤ 255)
    (hP : Accounts q D o C P) (h : put4 q D p₁ p₂ p₃ p₄ o C = some z) :
    Disjoint {p₁, p₂, p₃, p₄} P ∧ Accounts q D z.1 z.2 ({p₁, p₂, p₃, p₄} ∪ P) := by
  unfold put4 at h
  rw [ev_eq] at h
  cases hb : Nat.beq (Nat.land o (mask4 p₁ p₂ p₃ p₄)) 0 with
  | false => rw [hb] at h; exact absurd h (by simp)
  | true =>
    rw [hb] at h
    have hb' : o &&& mask4 p₁ p₂ p₃ p₄ = 0 := Nat.eq_of_beq_eq_true hb
    obtain ⟨C₁, h, l₁, e₁⟩ := addC_spec hD h
    obtain ⟨C₂, h, l₂, e₂⟩ := addC_spec hD h
    obtain ⟨C₃, h, l₃, e₃⟩ := addC_spec hD h
    obtain ⟨C₄, h, l₄, e₄⟩ := addC_spec hD h
    obtain rfl := Option.some.inj h
    have hm : ∀ x, x ∈ ({p₁, p₂, p₃, p₄} : Finset ℕ) ↔ (mask4 p₁ p₂ p₃ p₄).testBit x = true :=
      fun x => by rw [testBit_mask4]; simp
    refine ⟨Finset.disjoint_left.mpr fun x hx hxP => ?_, fun x hx => ?_, fun r => ⟨?_, ?_⟩⟩
    · have h1 := congrArg (fun y => y.testBit x) hb'
      simp only [Nat.testBit_and, (hm x).mp hx, hP.1 x hxP, Nat.zero_testBit] at h1
      exact absurd h1 (by simp)
    · change (o ||| mask4 p₁ p₂ p₃ p₄).testBit x = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Or.inr ((hm x).mp hx)
      · exact Or.inl (hP.1 x hx)
    · have hU : ({p₁, p₂, p₃, p₄} : Finset ℕ) ∪ P =
          insert p₄ (insert p₃ (insert p₂ (insert p₁ P))) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have c₁ := card_filter_insert_le q p₁ r P
      have c₂ := card_filter_insert_le q p₂ r (insert p₁ P)
      have c₃ := card_filter_insert_le q p₃ r (insert p₂ (insert p₁ P))
      have c₄ := card_filter_insert_le q p₄ r (insert p₃ (insert p₂ (insert p₁ P)))
      have c₀ := (hP.2 r).1
      have k₁ := e₁ r
      have k₂ := e₂ r
      have k₃ := e₃ r
      have k₄ := e₄ r
      rw [hU]
      change _ ≤ dg C₄ r
      change dg C₁ r = dg C r + (if r = p₁ % q then 1 else 0) at k₁
      change dg C₂ r = dg C₁ r + (if r = p₂ % q then 1 else 0) at k₂
      change dg C₃ r = dg C₂ r + (if r = p₃ % q then 1 else 0) at k₃
      change dg C₄ r = dg C₃ r + (if r = p₄ % q then 1 else 0) at k₄
      omega
    · have c₀ := (hP.2 r).2
      have step : ∀ {A A' t : ℕ}, dg A t < D →
          (∀ s, dg A' s = dg A s + if s = t then 1 else 0) → dg A r ≤ D → dg A' r ≤ D := by
        intro A A' t hl he hr
        rw [he r]
        by_cases hrt : r = t
        · subst hrt; rw [if_pos rfl]; exact hl
        · rw [if_neg hrt, add_zero]; exact hr
      exact step l₄ e₄ (step l₃ e₃ (step l₂ e₂ (step l₁ e₁ c₀)))

/-- The vertices of the 4-cycle `x, x + a, x + a + b, x + b`. -/
def sqAt (n x a b : ℕ) : Finset ℕ := {x % n, (x + a) % n, (x + (a + b)) % n, (x + b) % n}

lemma putSq_spec {n q D a b x o C : ℕ} {z : ℕ × ℕ} {P : Finset ℕ} (hD : D ≤ 255)
    (hP : Accounts q D o C P) (h : putSq n q D a b x o C = some z) :
    Disjoint (sqAt n x a b) P ∧ Accounts q D z.1 z.2 (sqAt n x a b ∪ P) := by
  unfold putSq at h
  rw [ev_eq, ev_eq, ev_eq, ev_eq] at h
  exact put4_spec hD hP h

lemma findSq_spec {n q D h a b o C : ℕ} {z : ℕ × ℕ} : ∀ {k x : ℕ},
    findSq n q D h a b o C k x = some z → ∃ t, putSq n q D a b (x + h * t) o C = some z
  | 0, _, h => by simp [findSq] at h
  | k + 1, x, hf => by
    unfold findSq at hf
    rw [ev_eq] at hf
    split at hf
    · next st h1 => exact ⟨0, by rw [mul_zero, add_zero]; exact h1.trans hf⟩
    · obtain ⟨t, ht⟩ := findSq_spec hf
      refine ⟨t + 1, ?_⟩
      have e : x + h * (t + 1) = Nat.add x h + h * t := by
        rw [Nat.add_eq, mul_add, mul_one, add_assoc, add_comm h]
      rw [e]
      exact ht

lemma placeAll_spec {n q D h a b k : ℕ} (hD : D ≤ 255) : ∀ {v o C : ℕ} {z : ℕ × ℕ} {P : Finset ℕ},
    Accounts q D o C P → placeAll n q D h a b k v o C = some z →
      ∃ (t : ℕ → ℕ) (Q : Finset ℕ), (∀ u < v, ∀ x ∈ sqAt n (u + h * t u) a b, x ∈ Q) ∧
        Disjoint Q P ∧ Accounts q D z.1 z.2 (Q ∪ P)
  | 0, o, C, z, P, hP, h => by
    have hz : some (o, C) = some z := h
    obtain rfl := Option.some.inj hz
    exact ⟨fun _ => 0, ∅, by simp, by simp, by simpa using hP⟩
  | v + 1, o, C, z, P, hP, hr => by
    unfold placeAll at hr
    split at hr
    · exact absurd hr (by simp)
    · next st h1 =>
      rw [ev_eq, ev_eq] at hr
      obtain ⟨t₀, h1⟩ := findSq_spec h1
      obtain ⟨hd₀, hP₁⟩ := putSq_spec hD hP h1
      obtain ⟨t, Q, hQ, hd, hA⟩ := placeAll_spec hD hP₁ hr
      rw [Finset.disjoint_union_right] at hd
      refine ⟨Function.update t v t₀, Q ∪ sqAt n (v + h * t₀) a b, fun u hu x hx => ?_,
        Finset.disjoint_union_left.mpr ⟨hd.2, hd₀⟩, by rwa [Finset.union_assoc]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
      · rw [Function.update_of_ne hu.ne] at hx
        exact Finset.mem_union_left _ (hQ u hu x hx)
      · rw [Function.update_self] at hx
        exact Finset.mem_union_right _ hx

/-- A successful run gives positions for all 4-cycles of both pairs. -/
lemma exists_pack {n q m a b c d : ℕ} (hm : 0 < m) (h : packOK n q m a b c d = true) :
    ∃ (t t' : ℕ → ℕ) (Q Q' : Finset ℕ),
      (∀ u < Nat.gcd (Nat.gcd n a) b,
        ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ Q) ∧
      (∀ u < Nat.gcd (Nat.gcd n c) d,
        ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n c) d * t' u) c d, x ∈ Q') ∧
      Disjoint Q Q' ∧ ∀ r, ((Q ∪ Q').filter fun p => p % q = r).card * 4 < m := by
  unfold packOK at h
  simp only [ev_eq] at h
  have hD : Nat.min (Nat.div (Nat.sub m 1) 4) 255 ≤ 255 := Nat.min_le_right _ _
  split at h
  · exact absurd h (by simp)
  · next st h1 =>
    obtain ⟨z, h2⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, Q, hQ, -, hA⟩ := placeAll_spec hD (accounts_zero q _) h1
    obtain ⟨t', Q', hQ', hd, hA'⟩ := placeAll_spec hD hA h2
    rw [Finset.union_empty] at hd hA'
    refine ⟨t, t', Q, Q', hQ, hQ', hd.symm, fun r => ?_⟩
    have h3 := (hA'.2 r).1.trans (hA'.2 r).2
    rw [Finset.union_comm] at h3
    have h4 : _ ≤ (m - 1) / 4 := h3.trans (Nat.min_le_left _ _)
    omega

attribute [irreducible] packOK

/-! ### Colourings -/

/-- The set that carries the last class may be enlarged. -/
def BlockColouring.mono {n c : ℕ} {J : Finset ℕ} {S S' : Finset (ZMod n)}
    (F : BlockColouring n J c S) (h : S ⊆ S') : BlockColouring n J c S' where
  f := F.f
  partner := F.partner
  distinct := F.distinct
  support := fun w j hj σ hn => h (F.support w j hj σ hn)

/-- Two blocks whose last classes do not meet form one block. -/
def BlockColouring.union {n c₁ c₂ : ℕ} {K₁ K₂ : Finset ℕ} {S₁ S₂ : Finset (ZMod n)}
    (F₁ : BlockColouring n K₁ c₁ S₁) (F₂ : BlockColouring n K₂ c₂ S₂) (hK : Disjoint K₁ K₂)
    (hS : Disjoint S₁ S₂) : BlockColouring n (K₁ ∪ K₂) (c₁ + c₂) (S₁ ∪ S₂) := by
  classical
  let f : ℕ → ZMod n → Option (Fin (c₁ + c₂)) × Bool := fun j w =>
    if j ∈ K₁ then ((F₁.f j w).1.map (Fin.castAdd c₂), (F₁.f j w).2)
    else ((F₂.f j w).1.map (Fin.natAdd c₁), (F₂.f j w).2)
  have h1 : ∀ w, ∀ j ∈ K₁, ∀ σ, hc f w j σ =
      ((hc F₁.f w j σ).1.map (Fin.castAdd c₂), (hc F₁.f w j σ).2) := fun w j hj σ => by
    cases σ <;> simp [hc, f, hj]
  have h2 : ∀ w, ∀ j ∈ K₂, ∀ σ, hc f w j σ =
      ((hc F₂.f w j σ).1.map (Fin.natAdd c₁), (hc F₂.f w j σ).2) := fun w j hj σ => by
    have : j ∉ K₁ := fun h => Finset.disjoint_left.mp hK h hj
    cases σ <;> simp [hc, f, this]
  have hcross : ∀ w, ∀ j ∈ K₁, ∀ j' ∈ K₂, ∀ σ σ', (hc f w j σ).1 ≠ (hc f w j' σ').1 := by
    intro w j hj j' hj' σ σ' he
    rw [h1 w j hj, h2 w j' hj'] at he
    have hA := F₁.support w j hj σ
    have hB := F₂.support w j' hj' σ'
    generalize (hc F₁.f w j σ).1 = x at he hA
    generalize (hc F₂.f w j' σ').1 = y at he hB
    cases x with
    | none =>
      cases y with
      | none => exact Finset.disjoint_left.mp hS (hA rfl) (hB rfl)
      | some y => simp at he
    | some x =>
      cases y with
      | none => simp at he
      | some y =>
        have := congrArg Fin.val (Option.some.inj he)
        have hx := x.isLt
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        lia
  have i1 : Function.Injective (Option.map (Fin.castAdd c₂ : Fin c₁ → Fin (c₁ + c₂))) :=
    Option.map_injective (Fin.castAdd_injective _ _)
  have i2 : Function.Injective (Option.map (Fin.natAdd c₁ : Fin c₂ → Fin (c₁ + c₂))) :=
    Option.map_injective (Fin.natAdd_injective _ _)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w j hj σ
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨j', hj', σ', hne, hcl⟩ := F₁.partner w j hj σ
      exact ⟨j', Finset.mem_union_left _ hj', σ', hne, by
        rw [h1 w j hj, h1 w j' hj']; exact congrArg (Option.map _) hcl⟩
    · obtain ⟨j', hj', σ', hne, hcl⟩ := F₂.partner w j hj σ
      exact ⟨j', Finset.mem_union_right _ hj', σ', hne, by
        rw [h2 w j hj, h2 w j' hj']; exact congrArg (Option.map _) hcl⟩
  · intro w j hj j' hj' σ σ' hne hcl
    rcases Finset.mem_union.mp hj with hj | hj <;> rcases Finset.mem_union.mp hj' with hj' | hj'
    · rw [h1 w j hj, h1 w j' hj'] at hcl ⊢
      exact F₁.distinct w j hj j' hj' σ σ' hne (i1 hcl)
    · exact absurd hcl (hcross w j hj j' hj' σ σ')
    · exact absurd hcl.symm (hcross w j' hj' j hj σ' σ)
    · rw [h2 w j hj, h2 w j' hj'] at hcl ⊢
      exact F₂.distinct w j hj j' hj' σ σ' hne (i2 hcl)
  · intro w j hj σ hn
    rcases Finset.mem_union.mp hj with hj | hj
    · rw [h1 w j hj] at hn
      exact Finset.mem_union_left _ (F₁.support w j hj σ (Option.map_eq_none_iff.mp hn))
    · rw [h2 w j hj] at hn
      exact Finset.mem_union_right _ (F₂.support w j hj σ (Option.map_eq_none_iff.mp hn))

/-- The 3-colouring of a component `C_k(a / h, b / h)`, `h = gcd(n, a, b)`, `n = h k`, `k ≥ 7`. -/
lemma exists_component_square {n a b : ℕ} (hno : n % 2 = 1) (hab : a ≠ b) (ha : 0 < a)
    (ha2 : 2 * a < n) (hb : 0 < b) (hb2 : 2 * b < n)
    (hbig : 7 ≤ n / Nat.gcd (Nat.gcd n a) b) :
    ∃ k a₁ b₁, n = Nat.gcd (Nat.gcd n a) b * k ∧ 7 ≤ k ∧ a = Nat.gcd (Nat.gcd n a) b * a₁ ∧
      b = Nat.gcd (Nat.gcd n a) b * b₁ ∧ Nonempty (BlockColouring k {a₁, b₁} 2
        {0, (a₁ : ZMod k), (a₁ : ZMod k) + b₁, (b₁ : ZMod k)}) := by
  classical
  set g := Nat.gcd (Nat.gcd n a) b with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  obtain ⟨m, hm⟩ : g ∣ n := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨a₁, ha₁⟩ : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨b₁, hb₁⟩ : g ∣ b := Nat.gcd_dvd_right _ _
  have hm7 : 7 ≤ m := by
    rwa [show n / g = m by rw [hm]; exact Nat.mul_div_cancel_left _ hg0] at hbig
  have hmo : m % 2 = 1 := by
    rw [hm, Nat.mul_mod] at hno
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp [h] at hno
    · exact h
  have hab₁ : a₁ ≠ b₁ := fun h => hab (by rw [ha₁, hb₁, h])
  have hlt : ∀ x, 2 * (g * x) < n → 2 * x < m := fun x hx => by
    rw [hm, show 2 * (g * x) = g * (2 * x) by ring] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  have hcon : Nat.gcd (Nat.gcd m a₁) b₁ = 1 := by
    have h : g * Nat.gcd (Nat.gcd m a₁) b₁ = g * 1 := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← hm, ← ha₁, ← hb₁, ← hg, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg0 h
  have : NeZero m := ⟨by lia⟩
  obtain ⟨F⟩ := exists_squareColouring hmo hm7 hab₁ (Nat.pos_of_mul_pos_left (ha₁ ▸ ha))
    (hlt _ (ha₁ ▸ ha2)) (Nat.pos_of_mul_pos_left (hb₁ ▸ hb)) (hlt _ (hb₁ ▸ hb2)) hcon
  exact ⟨m, a₁, b₁, hm, hm7, ha₁, hb₁, ⟨F.toBlock⟩⟩

/-- The pair `a, b` has a colouring of `C_n(a, b)` whose last class consists of the 4-cycles at the
positions `t`. -/
lemma exists_placed_pair {n a b : ℕ} [NeZero n] (hno : n % 2 = 1) (hab : a ≠ b) (ha : 0 < a)
    (ha2 : 2 * a < n) (hb : 0 < b) (hb2 : 2 * b < n)
    (hbig : 7 ≤ n / Nat.gcd (Nat.gcd n a) b) (t : ℕ → ℕ) {Q : Finset ℕ}
    (hQ : ∀ u < Nat.gcd (Nat.gcd n a) b,
      ∀ x ∈ sqAt n (u + Nat.gcd (Nat.gcd n a) b * t u) a b, x ∈ Q) :
    Nonempty (BlockColouring n {a, b} 2 (Finset.univ.filter fun w : ZMod n => w.val ∈ Q)) := by
  classical
  obtain ⟨k, a₁, b₁, hn, hk, ha₁, hb₁, ⟨F⟩⟩ := exists_component_square hno hab ha ha2 hb hb2 hbig
  have hg0 : 0 < Nat.gcd (Nat.gcd n a) b := Nat.gcd_pos_of_pos_right _ hb
  generalize Nat.gcd (Nat.gcd n a) b = h at *
  have : NeZero k := ⟨by lia⟩
  obtain ⟨G⟩ := F.exists_placed hn fun v => (t v : ZMod k)
  have himg : ({a₁, b₁} : Finset ℕ).image (h * ·) = {a, b} := by
    rw [Finset.image_insert, Finset.image_singleton, ← ha₁, ← hb₁]
  rw [himg] at G
  refine ⟨G.mono fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hw := (Finset.mem_filter.mp hw).2
  have key : ∀ x : ℕ, ((w.val / h : ℕ) : ZMod k) - (t (w.val % h) : ZMod k) = (x : ZMod k) →
      w.val = (w.val % h + h * t (w.val % h) + h * x) % n := fun x hx => by
    have h1 : ((w.val / h : ℕ) : ZMod k) = ((t (w.val % h) + x : ℕ) : ZMod k) := by
      push_cast; linear_combination hx
    have h2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1).mul_left' h
    rw [← hn] at h2
    have h3 := h2.add_left (w.val % h)
    rw [Nat.mod_add_div] at h3
    have h4 : w.val % n = w.val := Nat.mod_eq_of_lt (ZMod.val_lt w)
    rw [add_assoc, ← mul_add]
    exact h4.symm.trans h3
  refine hQ _ (Nat.mod_lt w.val hg0) _ ?_
  simp only [sqAt, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with hw | hw | hw | hw
  · left; simpa using key 0 (by simpa using hw)
  · right; left; rw [ha₁]; exact key a₁ hw
  · right; right; left; rw [ha₁, hb₁, ← mul_add]; exact key (a₁ + b₁) (by push_cast; exact hw)
  · right; right; right; rw [hb₁]; exact key b₁ hw

/-- **Three pairs, placed by first fit.** Let the six jumps of `C_n(J)` split into three pairs, each
of which generates a subgroup of order at least 7, and let `m` be the order of the subgroup of the
last one. If `packOK` places the 4-cycles of the first two pairs, the ecd index is 7.

**順に置いた3つの対。** `C_n(J)` の6つのジャンプが、位数が 7 以上の部分群を生成する3つの対に分かれる
とし、最後の対の生成する部分群の位数を `m` とする。`packOK` が初めの2つの対の 4 サイクルを
置ければ、ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_pack {n a b c d e f : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hJe : J = {e, f} ∪ ({a, b} ∪ {c, d})) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hd1 : Disjoint ({a, b} : Finset ℕ) {c, d})
    (hd2 : Disjoint ({e, f} : Finset ℕ) ({a, b} ∪ {c, d}))
    (h1 : 7 ≤ n / Nat.gcd (Nat.gcd n a) b) (h2 : 7 ≤ n / Nat.gcd (Nat.gcd n c) d)
    (h3 : 7 ≤ n / Nat.gcd (Nat.gcd n e) f)
    (h : packOK n (Nat.gcd (Nat.gcd n e) f) (n / Nat.gcd (Nat.gcd n e) f) a b c d = true) :
    EcdIndexEq (C n J) 7 := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hp : ∀ x, x ∈ J → 0 < x ∧ 2 * x < n := fun x hx => ⟨hJ.pos x hx, hJ.lt x hx⟩
  have pa := hp a (by simp [hJe])
  have pb := hp b (by simp [hJe])
  have pc := hp c (by simp [hJe])
  have pd := hp d (by simp [hJe])
  have pe := hp e (by simp [hJe])
  have pf := hp f (by simp [hJe])
  obtain ⟨t, t', Q, Q', hQ, hQ', hdQ, hcnt⟩ := exists_pack (by lia) h
  obtain ⟨F⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 h1 t hQ
  obtain ⟨G⟩ := exists_placed_pair hno hcd pc.1 pc.2 pd.1 pd.2 h2 t' hQ'
  obtain ⟨m, e₁, f₁, hn, hm, he, hf, ⟨H⟩⟩ :=
    exists_component_square hno hef pe.1 pe.2 pf.1 pf.2 h3
  have hg0 : 0 < Nat.gcd (Nat.gcd n e) f := Nat.gcd_pos_of_pos_right _ pf.1
  have hnm : n / Nat.gcd (Nat.gcd n e) f = m := by
    generalize Nat.gcd (Nat.gcd n e) f = q at *
    rw [hn]; exact Nat.mul_div_cancel_left _ hg0
  rw [hnm] at hcnt
  generalize Nat.gcd (Nat.gcd n e) f = q at *
  have : NeZero m := ⟨by lia⟩
  have hdS : Disjoint (Finset.univ.filter fun w : ZMod n => w.val ∈ Q)
      (Finset.univ.filter fun w : ZMod n => w.val ∈ Q') :=
    Finset.disjoint_filter.mpr fun w _ hw hw' => Finset.disjoint_left.mp hdQ hw hw'
  have himg : ({e₁, f₁} : Finset ℕ).image (q * ·) = {e, f} := by
    rw [Finset.image_insert, Finset.image_singleton, ← he, ← hf]
  have hne₁ : e₁ ≠ f₁ := fun h => hef (by rw [he, hf, h])
  have := ecdIndexEq_of_block_and_sparse hn H (F.union G hd1 hdS) (Finset.card_pair hne₁)
    (by rw [Finset.card_union_of_disjoint hd1, Finset.card_pair hab, Finset.card_pair hcd])
    (fun r => by
      refine lt_of_le_of_lt (Nat.mul_le_mul ?_ Finset.card_le_four) (hcnt r)
      refine Finset.card_le_card_of_injOn ZMod.val (fun w hw => ?_)
        fun x _ y _ hxy => ZMod.val_injective n hxy
      obtain ⟨hw, hr⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨?_, hr⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hw).2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hw).2)
    (by rw [himg]; exact hd2) (by rw [himg, ← hJe]; exact hJ)
    (by rw [himg, ← hJe]; exact ⟨a, by simp [hJe]⟩)
  rwa [himg, ← hJe] at this

end EcdCirculants
