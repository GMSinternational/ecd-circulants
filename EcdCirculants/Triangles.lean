import EcdCirculants.Circulant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Theorem 2: the circulants `C_{3m}(1, m)`

For every odd `m ≥ 3` the circulant `C_{3m}(1, m)` has ecd index `3`.

Write a vertex as `x + m·t` with `0 ≤ x < m` (the column) and `t ∈ {0, 1, 2}` (the level).  The
edges of jump `m` form the triangles `{x, x + m, x + 2m}`; the edges of jump `1` join column `x` to
column `x + 1`, and column `m - 1` to column `0` one level up.  The forward edges at `(x, t)` get
colours `tblL (type x) t` (jump `1`) and `tblF (type x) t` (jump `m`), where a colour `c ∈ {0,…,5}`
stands for class `⌊c/2⌋` and bit `c mod 2`, and `type x` is `0` for `x = 0`, `6` for `x = m - 1`,
`5` for `x = m - 2`, and otherwise `1` or `2` according to the parity of `x`.  The tables come
from a colouring of `C_21(1, 7)` that is periodic of period two in its middle columns, so that the
middle columns can be repeated: this is the strip-insertion argument, made explicit.
-/

namespace EcdCirculants

open SimpleGraph

/-- Colours of the forward jump-`1` edges, indexed by column type and level. -/
def tblL : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 5 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, _ => 4
  | 2, 0 => 1 | 2, 1 => 5 | 2, _ => 3
  | 5, 0 => 2 | 5, 1 => 4 | 5, _ => 1
  | _, 0 => 1 | _, 1 => 2 | _, _ => 4

/-- Colours of the forward jump-`m` edges, indexed by column type and level. -/
def tblF : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 4 | 0, _ => 5
  | 1, 0 => 4 | 1, 1 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, 1 => 2 | 2, _ => 5
  | 5, 0 => 3 | 5, 1 => 2 | 5, _ => 0
  | _, 0 => 3 | _, 1 => 5 | _, _ => 0

/-- The type of column `x` in `C_{3m}(1, m)`. -/
def colType (m x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = m - 1 then 6 else if x = m - 2 then 5 else if x % 2 = 1 then 1 else 2

/-- The local condition at a vertex, in terms of the colours of its four half-edges: every class
`⌊c/2⌋` occurring is met exactly twice, with different bits. -/
def OK4 (c : Fin 4 → ℕ) : Prop :=
  (∀ a : Fin 4, ∃ b : Fin 4, b ≠ a ∧ c b / 2 % 3 = c a / 2 % 3) ∧
    (∀ a b : Fin 4, a ≠ b → c a / 2 % 3 = c b / 2 % 3 → c a % 2 ≠ c b % 2)

instance (c : Fin 4 → ℕ) : Decidable (OK4 c) := by unfold OK4; infer_instance

/-- The four half-edge colours at the vertex in column `x`, level `t`: forward and backward
jump-`1` edges, forward and backward jump-`m` edges. -/
def localColours (m x t : ℕ) : Fin 4 → ℕ :=
  ![tblL (colType m x) t,
    if x = 0 then tblL (colType m (m - 1)) ((t + 2) % 3) else tblL (colType m (x - 1)) t,
    tblF (colType m x) t,
    tblF (colType m x) ((t + 2) % 3)]

lemma ok4_local {m x t : ℕ} (hm : 3 ≤ m) (hmo : Odd m) (hx : x < m) (ht : t < 3) :
    OK4 (localColours m x t) := by
  obtain ⟨q, rfl⟩ := hmo
  unfold localColours
  by_cases h0 : x = 0
  · subst h0
    have e1 : colType (2 * q + 1) 0 = 0 := by unfold colType; simp
    have e2 : colType (2 * q + 1) (2 * q + 1 - 1) = 6 := by unfold colType; split_ifs <;> lia
    rw [if_pos rfl, e1, e2]
    interval_cases t <;> decide
  rw [if_neg h0]
  by_cases h1 : x = 2 * q + 1 - 1
  · have e1 : colType (2 * q + 1) x = 6 := by unfold colType; split_ifs <;> lia
    have e2 : colType (2 * q + 1) (x - 1) = 5 := by unfold colType; split_ifs <;> lia
    rw [e1, e2]
    interval_cases t <;> decide
  by_cases h2 : x = 2 * q + 1 - 2
  · have e1 : colType (2 * q + 1) x = 5 := by unfold colType; split_ifs <;> lia
    by_cases hq : q = 1
    · have e2 : colType (2 * q + 1) (x - 1) = 0 := by unfold colType; split_ifs <;> lia
      rw [e1, e2]
      interval_cases t <;> decide
    · have e2 : colType (2 * q + 1) (x - 1) = 2 := by
        unfold colType; split_ifs <;> first | lia | (exfalso; lia)
      rw [e1, e2]
      interval_cases t <;> decide
  by_cases hodd : x % 2 = 1
  · have e1 : colType (2 * q + 1) x = 1 := by unfold colType; split_ifs <;> lia
    by_cases hx1 : x = 1
    · have e2 : colType (2 * q + 1) (x - 1) = 0 := by unfold colType; split_ifs <;> lia
      rw [e1, e2]
      interval_cases t <;> decide
    · have e2 : colType (2 * q + 1) (x - 1) = 2 := by unfold colType; split_ifs <;> lia
      rw [e1, e2]
      interval_cases t <;> decide
  · have e1 : colType (2 * q + 1) x = 2 := by unfold colType; split_ifs <;> lia
    have e2 : colType (2 * q + 1) (x - 1) = 1 := by unfold colType; split_ifs <;> lia
    rw [e1, e2]
    interval_cases t <;> decide

lemma divmod_eq {m y s : ℕ} (hy : y < m) : (y + m * s) % m = y ∧ (y + m * s) / m = s := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hy
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hy, zero_add]

lemma mod_three_mul {m y s : ℕ} (hy : y < 3 * m) : (y + 3 * m * s) % (3 * m) = y := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- Coordinates of `v - 1`. -/
lemma coords_sub_one {m x t : ℕ} (hm : 0 < m) (hx : x < m) (ht : t < 3) :
    (x = 0 → (x + m * t + (3 * m - 1)) % (3 * m) % m = m - 1 ∧
        (x + m * t + (3 * m - 1)) % (3 * m) / m = (t + 2) % 3) ∧
      (x ≠ 0 → (x + m * t + (3 * m - 1)) % (3 * m) % m = x - 1 ∧
        (x + m * t + (3 * m - 1)) % (3 * m) / m = t) := by
  interval_cases t
  · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      rw [show 0 + m * 0 + (3 * m - 1) = (m - 1) + m * 2 by lia,
        Nat.mod_eq_of_lt (show (m - 1) + m * 2 < 3 * m by lia)]
      exact divmod_eq (by lia)
    · rw [show x + m * 0 + (3 * m - 1) = (x - 1 + m * 0) + 3 * m * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
  · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      rw [show 0 + m * 1 + (3 * m - 1) = (m - 1 + m * 0) + 3 * m * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
    · rw [show x + m * 1 + (3 * m - 1) = (x - 1 + m * 1) + 3 * m * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
  · refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      rw [show 0 + m * 2 + (3 * m - 1) = (m - 1 + m * 1) + 3 * m * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)
    · rw [show x + m * 2 + (3 * m - 1) = (x - 1 + m * 2) + 3 * m * 1 by lia,
        mod_three_mul (by lia)]
      exact divmod_eq (by lia)

/-- Coordinates of `v - m`. -/
lemma coords_sub_m {m x t : ℕ} (hm : 0 < m) (hx : x < m) (ht : t < 3) :
    (x + m * t + (3 * m - m)) % (3 * m) % m = x ∧
      (x + m * t + (3 * m - m)) % (3 * m) / m = (t + 2) % 3 := by
  interval_cases t
  · rw [show x + m * 0 + (3 * m - m) = x + m * 2 by lia,
      Nat.mod_eq_of_lt (show x + m * 2 < 3 * m by lia)]
    exact divmod_eq hx
  · rw [show x + m * 1 + (3 * m - m) = (x + m * 0) + 3 * m * 1 by lia, mod_three_mul (by lia)]
    exact divmod_eq hx
  · rw [show x + m * 2 + (3 * m - m) = (x + m * 1) + 3 * m * 1 by lia, mod_three_mul (by lia)]
    exact divmod_eq hx

lemma val_sub_natCast {n : ℕ} [NeZero n] (v : ZMod n) {j : ℕ} (hj : j ≤ n) :
    (v - (j : ZMod n)).val = (v.val + (n - j)) % n := by
  have : v - (j : ZMod n) = ((v.val + (n - j) : ℕ) : ZMod n) := by
    push_cast [Nat.cast_sub hj, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  rw [this, ZMod.val_natCast]

/-- **Theorem 2.** For every odd `m ≥ 3`, the circulant `C_{3m}(1, m)` has ecd index `3`. -/
theorem ecdIndexEq_three_mul {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) :
    EcdIndexEq (C (3 * m) {1, m}) 3 := by
  classical
  have hn : NeZero (3 * m) := ⟨by lia⟩
  set J : Finset ℕ := {1, m} with hJdef
  have h1m : (1 : ℕ) ≠ m := by lia
  have hcard : J.card = 2 := Finset.card_pair h1m
  have hJ : GoodJumps (3 * m) J :=
    { odd := by obtain ⟨q, rfl⟩ := hmo; exact ⟨3 * q + 1, by ring⟩
      pos := by intro j hj; simp only [hJdef, Finset.mem_insert, Finset.mem_singleton] at hj; lia
      lt := by intro j hj; simp only [hJdef, Finset.mem_insert, Finset.mem_singleton] at hj; lia }
  have hK : J.card + 1 = 3 := by rw [hcard]
  suffices H : EcdIndexEq (C (3 * m) J) (J.card + 1) by rwa [hK] at H
  -- colours as (class, bit)
  let col : ℕ → Fin (J.card + 1) × Bool := fun c =>
    (⟨c / 2 % (J.card + 1), Nat.mod_lt _ (by lia)⟩, decide (c % 2 = 1))
  let g : ℕ → ZMod (3 * m) → Fin (J.card + 1) × Bool := fun j v =>
    col (if j = 1 then tblL (colType m (v.val % m)) (v.val / m)
      else tblF (colType m (v.val % m)) (v.val / m))
  -- the four half-edges
  have hm1 : (1 : ℕ) ∈ J := by simp [hJdef]
  have hmm : m ∈ J := by simp [hJdef]
  let e : Fin 4 → HalfEdge J :=
    ![(⟨1, hm1⟩, true), (⟨1, hm1⟩, false), (⟨m, hmm⟩, true), (⟨m, hmm⟩, false)]
  have he_surj : ∀ h : HalfEdge J, ∃ i, e i = h := by
    rintro ⟨⟨j, hj⟩, σ⟩
    simp only [hJdef, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> cases σ
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  have he_inj : Function.Injective e := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [e]
  -- the colours of the four half-edges
  have hloc : ∀ v : ZMod (3 * m), ∀ i : Fin 4,
      hcol g v (e i) = col (localColours m (v.val % m) (v.val / m) i) := by
    intro v i
    have hv := ZMod.val_lt v
    have hm0 : 0 < m := by lia
    have hx : v.val % m < m := Nat.mod_lt _ hm0
    have ht : v.val / m < 3 := by
      rw [Nat.div_lt_iff_lt_mul hm0]; lia
    have hvx : v.val = v.val % m + m * (v.val / m) := (Nat.mod_add_div _ _).symm
    have hmne : m ≠ 1 := by lia
    fin_cases i
    · show g 1 v = col (localColours m (v.val % m) (v.val / m) 0)
      simp [g, localColours]
    · have hval : (v - ((1 : ℕ) : ZMod (3 * m))).val = (v.val + (3 * m - 1)) % (3 * m) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_one hm0 hx ht
      rw [← hvx] at hc
      show g 1 (v - ((1 : ℕ) : ZMod (3 * m))) = col (localColours m (v.val % m) (v.val / m) 1)
      simp only [g, if_pos rfl, hval]
      by_cases hx0 : v.val % m = 0
      · obtain ⟨h1, h2⟩ := hc.1 hx0
        rw [h1, h2]; simp [localColours, hx0]
      · obtain ⟨h1, h2⟩ := hc.2 hx0
        rw [h1, h2]; simp [localColours, hx0]
    · show g m v = col (localColours m (v.val % m) (v.val / m) 2)
      simp [g, localColours, hmne]
    · have hval : (v - ((m : ℕ) : ZMod (3 * m))).val = (v.val + (3 * m - m)) % (3 * m) :=
        val_sub_natCast v (by lia)
      have hc := coords_sub_m hm0 hx ht
      rw [← hvx] at hc
      show g m (v - ((m : ℕ) : ZMod (3 * m))) = col (localColours m (v.val % m) (v.val / m) 3)
      simp only [g, if_neg hmne, hval]
      rw [hc.1, hc.2]
      simp [localColours]
  have hok : ∀ v : ZMod (3 * m), OK4 (localColours m (v.val % m) (v.val / m)) := by
    intro v
    have hv := ZMod.val_lt v
    have hm0 : 0 < m := by lia
    exact ok4_local hm hmo (Nat.mod_lt _ hm0) (by rw [Nat.div_lt_iff_lt_mul hm0]; lia)
  have hcls : ∀ a b : ℕ, (col a).1 = (col b).1 ↔ a / 2 % 3 = b / 2 % 3 := by
    intro a b
    simp only [col, Fin.mk.injEq, hK]
  refine ecdIndexEq_of_local hJ ⟨1, hm1⟩ g ?_ ?_
  · intro v h
    obtain ⟨i, rfl⟩ := he_surj h
    obtain ⟨b, hb, hbc⟩ := (hok v).1 i
    refine ⟨e b, fun h => hb (he_inj h), ?_⟩
    rw [hloc, hloc, hcls]
    exact hbc
  · intro v h h' hne hc
    obtain ⟨i, rfl⟩ := he_surj h
    obtain ⟨i', rfl⟩ := he_surj h'
    rw [hloc, hloc, hcls] at hc
    rw [hloc, hloc]
    have := (hok v).2 i i' (fun h => hne (by rw [h])) hc
    simp only [col, ne_eq, decide_eq_decide]
    lia

end EcdCirculants
