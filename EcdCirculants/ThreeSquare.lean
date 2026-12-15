import EcdCirculants.Straight
import EcdCirculants.Triangles

/-!
# `C_{3m}(1, m)` with third class a single 4-cycle

For odd `m ≥ 5`, a local 3-colouring of `C_{3m}(1, m)` whose class `2` is exactly the 4-cycle
`{0, 1, 1 + m, m}`.  Same coordinates as `Triangles.lean`: the vertex `x + m·t` (`0 ≤ x < m`,
`t < 3`); the forward edges at `(x, t)` get colours `sqL (sqType m x) t` (jump `1`) and
`sqF (sqType m x) t` (jump `m`), a colour `c` standing for class `c / 2` and bit `c % 2`.
Column types: `0` (`x = 0`), `1` (`x = 1`), `6` (`x = m - 1`), and otherwise `2` (even) or
`3` (odd).  The table was found by a SAT search on several `m` at once.
-/

namespace EcdCirculants

/-- Colours of the forward jump-`1` edges, by column type and level. -/
def sqL : ℕ → ℕ → ℕ
  | 0, 0 => 5 | 0, 1 => 5 | 0, _ => 0
  | 1, 0 => 2 | 1, 1 => 3 | 1, _ => 1
  | 2, 0 => 3 | 2, 1 => 0 | 2, _ => 3
  | 3, 0 => 2 | 3, 1 => 3 | 3, _ => 1
  | _, 0 => 0 | _, 1 => 2 | _, _ => 2

/-- Colours of the forward jump-`m` edges, by column type and level. -/
def sqF : ℕ → ℕ → ℕ
  | 0, 0 => 4 | 0, 1 => 1 | 0, _ => 3
  | 1, 0 => 4 | 1, 1 => 2 | 1, _ => 3
  | 2, 0 => 1 | 2, 1 => 2 | 2, _ => 0
  | 3, 0 => 1 | 3, 1 => 2 | 3, _ => 0
  | _, 0 => 1 | _, 1 => 0 | _, _ => 3

/-- Column type. -/
def sqType (m x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else if x = m - 1 then 6 else if x % 2 = 0 then 2 else 3

/-- The four half-edge colours at `(x, t)`: jump `1` forward, backward, jump `m` forward,
backward. -/
def sqLocal (m x t : ℕ) : Fin 4 → ℕ :=
  ![sqL (sqType m x) t,
    if x = 0 then sqL (sqType m (m - 1)) ((t + 2) % 3) else sqL (sqType m (x - 1)) t,
    sqF (sqType m x) t,
    sqF (sqType m x) ((t + 2) % 3)]

/-- No half-edge of class `2`. -/
def NoTwo (c : Fin 4 → ℕ) : Prop := ∀ i, c i / 2 % 3 ≠ 2

instance (c : Fin 4 → ℕ) : Decidable (NoTwo c) := by unfold NoTwo; infer_instance

lemma sq_local {m x t : ℕ} (hm : 5 ≤ m) (hmo : Odd m) (hx : x < m) (ht : t < 3) :
    OK4 (sqLocal m x t) ∧ (2 ≤ x ∨ t = 2 → NoTwo (sqLocal m x t)) := by
  obtain ⟨q, rfl⟩ := hmo
  unfold sqLocal
  by_cases h0 : x = 0
  · subst h0
    have e1 : sqType (2 * q + 1) 0 = 0 := by unfold sqType; simp
    have e2 : sqType (2 * q + 1) (2 * q + 1 - 1) = 6 := by unfold sqType; split_ifs <;> lia
    rw [if_pos rfl, e1, e2]
    interval_cases t <;> decide
  rw [if_neg h0]
  by_cases h1 : x = 1
  · subst h1
    have e1 : sqType (2 * q + 1) 1 = 1 := by unfold sqType; simp
    have e2 : sqType (2 * q + 1) (1 - 1) = 0 := by unfold sqType; simp
    rw [e1, e2]
    interval_cases t <;> decide
  have hx2 : 2 ≤ x := by lia
  refine ⟨?_, fun _ => ?_⟩ <;>
  · by_cases hl : x = 2 * q + 1 - 1
    · have e1 : sqType (2 * q + 1) x = 6 := by unfold sqType; rw [if_neg h0, if_neg h1, if_pos hl]
      have e2 : sqType (2 * q + 1) (x - 1) = 3 := by unfold sqType; split_ifs <;> lia
      rw [e1, e2]
      interval_cases t <;> decide
    by_cases hev : x % 2 = 0
    · have e1 : sqType (2 * q + 1) x = 2 := by unfold sqType; rw [if_neg h0, if_neg h1, if_neg hl, if_pos hev]
      by_cases hx2' : x = 2
      · have e2 : sqType (2 * q + 1) (x - 1) = 1 := by unfold sqType; split_ifs <;> lia
        rw [e1, e2]
        interval_cases t <;> decide
      · have e2 : sqType (2 * q + 1) (x - 1) = 3 := by unfold sqType; split_ifs <;> lia
        rw [e1, e2]
        interval_cases t <;> decide
    · have e1 : sqType (2 * q + 1) x = 3 := by unfold sqType; rw [if_neg h0, if_neg h1, if_neg hl, if_neg hev]
      have e2 : sqType (2 * q + 1) (x - 1) = 2 := by unfold sqType; split_ifs <;> lia
      rw [e1, e2]
      interval_cases t <;> decide

/-- Colour code: class `c / 2`, bit `c % 2`. -/
def cc3 (c : ℕ) : Fin 3 × Bool := (⟨c / 2 % 3, Nat.mod_lt _ (by norm_num)⟩, decide (c % 2 = 1))

lemma quad4_of_ok4 {c : Fin 4 → ℕ} (h : OK4 c) :
    Quad4 (q4 (cc3 (c 0)) (cc3 (c 1)) (cc3 (c 2)) (cc3 (c 3))) := by
  have hq : ∀ k, q4 (cc3 (c 0)) (cc3 (c 1)) (cc3 (c 2)) (cc3 (c 3)) k = cc3 (c k) := by
    intro k; fin_cases k <;> rfl
  have hcls : ∀ a b : ℕ, (cc3 a).1 = (cc3 b).1 ↔ a / 2 % 3 = b / 2 % 3 := by
    intro a b; simp only [cc3, Fin.mk.injEq]
  refine ⟨fun k => ?_, fun k k' hne hk => ?_⟩
  · obtain ⟨k', hk', e⟩ := h.1 k
    exact ⟨k', hk', by rw [hq, hq, hcls]; exact e⟩
  · rw [hq, hq, hcls] at hk
    rw [hq, hq]
    have := h.2 k k' hne hk
    simp only [cc3, ne_eq, decide_eq_decide]
    lia

/-- The 4-cycle `{0, 1, 1 + m, m}`. -/
def sqSet (m : ℕ) : Finset (ZMod (3 * m)) :=
  {((0 : ℕ) : ZMod (3 * m)), ((1 : ℕ) : ZMod (3 * m)), ((m : ℕ) : ZMod (3 * m)),
    ((m + 1 : ℕ) : ZMod (3 * m))}

/-- **`C_{3m}(1, m)`, third class one 4-cycle.** -/
def sqColouring {m : ℕ} (hm : 5 ≤ m) (hmo : Odd m) : PairColouring (3 * m) (1, m) (sqSet m) := by
  classical
  have hn : NeZero (3 * m) := ⟨by lia⟩
  have hm0 : 0 < m := by lia
  have hmne : (1 : ℕ) ≠ m := by lia
  -- coordinates
  have hxt : ∀ v : ZMod (3 * m), v.val % m < m ∧ v.val / m < 3 ∧
      v.val = v.val % m + m * (v.val / m) := by
    intro v
    have hv := ZMod.val_lt v
    exact ⟨Nat.mod_lt _ hm0, by rw [Nat.div_lt_iff_lt_mul hm0]; lia,
      (Nat.mod_add_div _ _).symm⟩
  let FA : ZMod (3 * m) → Fin 3 × Bool := fun v => cc3 (sqL (sqType m (v.val % m)) (v.val / m))
  let FB : ZMod (3 * m) → Fin 3 × Bool := fun v => cc3 (sqF (sqType m (v.val % m)) (v.val / m))
  have hloc : ∀ v : ZMod (3 * m),
      FA v = cc3 (sqLocal m (v.val % m) (v.val / m) 0) ∧
      FA (v - ((1 : ℕ) : ZMod (3 * m))) = cc3 (sqLocal m (v.val % m) (v.val / m) 1) ∧
      FB v = cc3 (sqLocal m (v.val % m) (v.val / m) 2) ∧
      FB (v - ((m : ℕ) : ZMod (3 * m))) = cc3 (sqLocal m (v.val % m) (v.val / m) 3) := by
    intro v
    obtain ⟨hx, ht, hvx⟩ := hxt v
    refine ⟨by simp [FA, sqLocal], ?_, by simp [FB, sqLocal], ?_⟩
    · have hval : (v - ((1 : ℕ) : ZMod (3 * m))).val = (v.val + (3 * m - 1)) % (3 * m) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_one hm0 hx ht
      rw [← hvx] at hc
      simp only [FA, hval]
      by_cases hx0 : v.val % m = 0
      · obtain ⟨h1, h2⟩ := hc.1 hx0
        rw [h1, h2]; simp [sqLocal, hx0]
      · obtain ⟨h1, h2⟩ := hc.2 hx0
        rw [h1, h2]; simp [sqLocal, hx0]
    · have hval : (v - ((m : ℕ) : ZMod (3 * m))).val = (v.val + (3 * m - m)) % (3 * m) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_m hm0 hx ht
      rw [← hvx] at hc
      simp only [FB, hval]
      rw [hc.1, hc.2]
      simp [sqLocal]
  refine pairColouringOfQuad hmne FA FB (sqSet m) (fun w => ?_) (fun w hw2 => ?_)
  · obtain ⟨h0, h1, h2, h3⟩ := hloc w
    obtain ⟨hx, ht, -⟩ := hxt w
    rw [h0, h1, h2, h3]
    exact quad4_of_ok4 (sq_local hm hmo hx ht).1
  · obtain ⟨h0, h1, h2, h3⟩ := hloc w
    obtain ⟨hx, ht, hvx⟩ := hxt w
    have hsmall : w.val % m ≤ 1 ∧ w.val / m ≤ 1 := by
      by_contra hcon
      have hno := (sq_local hm hmo hx ht).2 (by lia)
      rw [h0, h1, h2, h3] at hw2
      rcases hw2 with e | e | e | e <;> simp only [cc3, Fin.ext_iff] at e
      exacts [hno 0 e, hno 1 e, hno 2 e, hno 3 e]
    have hw : w = ((w.val : ℕ) : ZMod (3 * m)) := (ZMod.natCast_zmod_val w).symm
    have hcases : w.val = 0 ∨ w.val = 1 ∨ w.val = m ∨ w.val = m + 1 := by
      have : w.val / m = 0 ∨ w.val / m = 1 := by lia
      rcases this with e | e <;> rw [e] at hvx <;> lia
    rw [hw]
    simp only [sqSet, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with e | e | e | e <;> rw [e] <;> simp

end EcdCirculants
