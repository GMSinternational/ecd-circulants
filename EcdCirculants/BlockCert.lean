import EcdCirculants.Blocks
import EcdCirculants.Cert

/-!
# Block colourings from certificates

A certificate lists the jumps with rows of colours packed as in `Cert.lean`.  Outside the vertices
in `Q` only the colours below `2 c` may occur, and at the vertices in `Q` the colours below
`2 c + 2`.  `BlockColouring.ofCheck` turns a successful check into a block colouring with last
class in `Q`.
-/

namespace EcdCirculants

open Cert

/-- The local check at all vertices. -/
def blockCheck (m c : ℕ) (Q : List ℕ) (JR : List (ℕ × ℕ)) : Bool :=
  (List.range m).all fun v => checkV m (if Q.contains v then 2 * c + 2 else 2 * c) JR v

/-- The row of the jump `j`. -/
def rowOf : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, r) :: t, j => if j = k then r else rowOf t j

lemma rowOf_eq : ∀ {JR : List (ℕ × ℕ)}, (JR.map Prod.fst).Nodup → ∀ p ∈ JR, rowOf JR p.1 = p.2
  | [], _, p, hp => absurd hp List.not_mem_nil
  | (k, r) :: t, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [rowOf]
    · have : p.1 ≠ k := fun h => hnd.1 (List.mem_map.mpr ⟨p, hp, h⟩)
      rw [rowOf, if_neg this]
      exact rowOf_eq hnd.2 p hp

/-- The colour of a half-edge. -/
def cN (m v : ℕ) (p : ℕ × ℕ) (σ : Bool) : ℕ := cget p.2 (if σ then v else (v + m - p.1) % m)

lemma mem_colsAt {m v c : ℕ} : ∀ {JR : List (ℕ × ℕ)},
    c ∈ colsAt m v JR ↔ ∃ p ∈ JR, ∃ σ, cN m v p σ = c
  | [] => by simp [colsAt]
  | (j, r) :: t => by
    rw [colsAt, List.mem_cons, List.mem_cons, mem_colsAt (JR := t)]
    constructor
    · rintro (h | h | ⟨p, hp, h⟩)
      · exact ⟨(j, r), by simp, true, by simp [cN, h]⟩
      · exact ⟨(j, r), by simp, false, by simp [cN, h]⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
    · rintro ⟨p, hp, σ, h⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · cases σ
        · exact Or.inr (Or.inl (by simp [← h, cN]))
        · exact Or.inl (by simp [← h, cN])
      · exact Or.inr (Or.inr ⟨p, hp, σ, h⟩)

lemma colsAt_inj {m v : ℕ} : ∀ {JR : List (ℕ × ℕ)}, (colsAt m v JR).Nodup →
    ∀ p ∈ JR, ∀ p' ∈ JR, ∀ σ σ', cN m v p σ = cN m v p' σ' → p = p' ∧ σ = σ'
  | [], _, p, hp => absurd hp List.not_mem_nil
  | (j, r) :: t, hnd, p, hp => by
    intro p' hp' σ σ' h
    rw [colsAt, List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨h1, h2, h3⟩ := hnd
    rw [List.mem_cons, not_or] at h1
    have e1 : ∀ σ, ∀ x ∈ t, ∀ σ', cN m v (j, r) σ ≠ cN m v x σ' := fun σ x hx σ' he => by
      have hx' : cN m v x σ' ∈ colsAt m v t := mem_colsAt.mpr ⟨x, hx, σ', rfl⟩
      rw [← he] at hx'
      cases σ
      · exact h2 (by simpa [cN] using hx')
      · exact h1.2 (by simpa [cN] using hx')
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hp' with rfl | hp'
    · refine ⟨rfl, ?_⟩
      cases σ <;> cases σ' <;> first | rfl | skip
      · exact absurd h.symm (by simpa [cN] using h1.1)
      · exact absurd h (by simpa [cN] using h1.1)
    · exact absurd h (e1 σ p' hp' σ')
    · exact absurd h.symm (e1 σ' p hp σ)
    · exact colsAt_inj h3 p hp p' hp' σ σ' h

/-- Class and bit of a colour. -/
def decode (c x : ℕ) : Option (Fin c) × Bool :=
  (if h : x / 2 < c then some ⟨x / 2, h⟩ else none, decide (x % 2 = 1))

lemma decode_fst {c x y : ℕ} (hx : x < 2 * c + 2) (hy : y < 2 * c + 2) :
    (decode c x).1 = (decode c y).1 ↔ x / 2 = y / 2 := by
  unfold decode
  by_cases h1 : x / 2 < c <;> by_cases h2 : y / 2 < c <;> simp [h1, h2] <;> lia

lemma cN_mem {m v : ℕ} {JR : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ JR) (σ : Bool) :
    cN m v p σ ∈ colsAt m v JR := mem_colsAt.mpr ⟨p, hp, σ, rfl⟩

/-- A checked certificate is a block colouring. -/
def BlockColouring.ofCheck {m c : ℕ} [NeZero m] {Q : List ℕ} {JR : List (ℕ × ℕ)} (hc7 : c ≤ 7)
    (hnd : (JR.map Prod.fst).Nodup) (hle : ∀ p ∈ JR, p.1 ≤ m) (h : blockCheck m c Q JR = true) :
    BlockColouring m (JR.map Prod.fst).toFinset c (Q.map fun x : ℕ => (x : ZMod m)).toFinset := by
  classical
  let f : ℕ → ZMod m → Option (Fin c) × Bool := fun j w => decode c (cget (rowOf JR j) w.val)
  have hhc : ∀ w, ∀ p ∈ JR, ∀ σ, hc f w p.1 σ = decode c (cN m w.val p σ) := by
    intro w p hp σ
    cases σ
    · simp only [hc, f, cN, Bool.false_eq_true, if_false]
      rw [rowOf_eq hnd p hp, val_sub_natCast _ (hle p hp), Nat.add_sub_assoc (hle p hp)]
    · simp only [hc, f, cN, if_true]
      rw [rowOf_eq hnd p hp]
  have hloc : ∀ w : ZMod m, ∃ b, b ≤ 2 * c + 2 ∧ (w.val ∉ Q → b ≤ 2 * c) ∧
      (∀ x ∈ colsAt m w.val JR, x < b ∧ Cert.partner x ∈ colsAt m w.val JR) ∧
      (colsAt m w.val JR).Nodup := by
    intro w
    have h1 := List.all_eq_true.mp h w.val (List.mem_range.mpr (ZMod.val_lt w))
    refine ⟨if Q.contains w.val then 2 * c + 2 else 2 * c, by split <;> lia,
      fun hw => by simp [hw], ?_⟩
    generalize hb : (if Q.contains w.val then 2 * c + 2 else 2 * c) = b at h1
    have hb16 : b ≤ 16 := by rw [← hb]; split <;> lia
    exact checkV_spec hb16 h1
  have hJ : ∀ j ∈ (JR.map Prod.fst).toFinset, ∃ p ∈ JR, p.1 = j := fun j hj => by
    simpa using hj
  have hmem : ∀ p ∈ JR, p.1 ∈ (JR.map Prod.fst).toFinset := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w j hj σ
    obtain ⟨p, hp, rfl⟩ := hJ j hj
    obtain ⟨b, hb, -, h1, h2⟩ := hloc w
    have hx := cN_mem (m := m) (v := w.val) hp σ
    obtain ⟨hlt, hpa⟩ := h1 _ hx
    obtain ⟨p', hp', σ', he⟩ := mem_colsAt.mp hpa
    have hlt' := (h1 _ hpa).1
    refine ⟨p'.1, hmem p' hp', σ', fun hh => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj hh
      have e3 : p' = p := Prod.ext e1 (by rw [← rowOf_eq hnd p' hp', ← rowOf_eq hnd p hp, e1])
      rw [e3, e2] at he
      unfold Cert.partner at he; split_ifs at he <;> lia
    · rw [hhc w p' hp', hhc w p hp, he, decode_fst (by lia) (by lia)]
      unfold Cert.partner; split_ifs <;> lia
  · intro w j hj j' hj' σ σ' hne hcl
    obtain ⟨p, hp, rfl⟩ := hJ j hj
    obtain ⟨p', hp', rfl⟩ := hJ j' hj'
    obtain ⟨b, hb, -, h1, h2⟩ := hloc w
    have l1 := (h1 _ (cN_mem (m := m) (v := w.val) hp σ)).1
    have l2 := (h1 _ (cN_mem (m := m) (v := w.val) hp' σ')).1
    rw [hhc w p hp, hhc w p' hp'] at hcl ⊢
    rw [decode_fst (by lia) (by lia)] at hcl
    have hxy : cN m w.val p σ ≠ cN m w.val p' σ' := fun he => hne (by
      obtain ⟨e1, e2⟩ := colsAt_inj h2 p hp p' hp' σ σ' he
      rw [e1, e2])
    simp only [decode, ne_eq, decide_eq_decide]
    lia
  · intro w j hj σ hnone
    obtain ⟨p, hp, rfl⟩ := hJ j hj
    obtain ⟨b, hb, hb', h1, -⟩ := hloc w
    have l1 := (h1 _ (cN_mem (m := m) (v := w.val) hp σ)).1
    rw [hhc w p hp] at hnone
    by_contra hw
    have hwQ : w.val ∉ Q := fun hq => hw (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨w.val, hq, ZMod.natCast_zmod_val w⟩))
    have := hb' hwQ
    unfold decode at hnone
    simp only [dite_eq_right_iff, reduceCtorEq, imp_false] at hnone
    lia

end EcdCirculants
