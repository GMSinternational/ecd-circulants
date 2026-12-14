import EcdCirculants.Straight

/-!
# Side conditions of the case table, derived from `s t ≡ 1 (mod n)` (draft)
-/

namespace EcdCirculants

section

variable {n : ℕ}

/-- A natural number below `2n` that vanishes modulo `n` is `0` or `n`. -/
lemma zero_or_self {x : ℕ} (h : (x : ZMod n) = 0) (hx : x < 2 * n) : x = 0 ∨ x = n := by
  rw [ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, rfl⟩ := h
  rcases k with _ | _ | k
  · left; simp
  · right; simp
  · exfalso; simp only [Nat.mul_succ] at hx; omega

/-- `s + m ≡ 0` from `s = n - m`. -/
lemma add_eq_zero_of_eq_sub {s m : ℕ} (h : s + m = n) : (s : ZMod n) + m = 0 := by
  have : ((s + m : ℕ) : ZMod n) = 0 := by rw [h]; exact ZMod.natCast_self n
  push_cast at this; exact this

/-- Side conditions of case `H` (`s > n/2`, `n/3 < t < n/2`). -/
lemma hyps_H {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hnodd : n % 2 = 1) (hse : s % 2 = 0)
    (hto : t % 2 = 1) (hsn : s < n) (hs1 : n < 2 * s) (ht1 : n < 3 * t)
    (ht2 : 2 * t < n) : s + 3 < n ∧ n + 2 ≤ 3 * t ∧ 2 * t + 2 ≤ n := by
  refine ⟨?_, by omega, ?_⟩
  · by_contra hc
    rcases (show s + 1 = n ∨ s + 3 = n by omega) with h | h
    · have A := add_eq_zero_of_eq_sub h
      have : ((t + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; linear_combination (t : ZMod n) * A - hst
      rcases zero_or_self this (by omega) with h' | h' <;> omega
    · have A := add_eq_zero_of_eq_sub h
      have : ((3 * t + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; linear_combination (t : ZMod n) * A - hst
      rcases zero_or_self this (by omega) with h' | h' <;> omega
  · by_contra hc
    have C : ((2 * t + 1 : ℕ) : ZMod n) = 0 := by
      rw [show 2 * t + 1 = n by omega]; exact ZMod.natCast_self n
    have : ((s + 2 : ℕ) : ZMod n) = 0 := by
      push_cast at C ⊢; linear_combination (s : ZMod n) * C - 2 * hst
    rcases zero_or_self this (by omega) with h' | h' <;> omega


/-- `t ≠ 1` (else `s ≡ 1`), for even `s`. -/
lemma t_ne_one {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hse : s % 2 = 0) (hsn : s < n)
    (hn : 2 ≤ n) : t ≠ 1 := by
  rintro rfl
  have : (s : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hst
  have := natCast_inj_of_lt hsn (by omega) this
  omega

/-- Side conditions of case `E` (`s > n/2`, `t < n/3`). -/
lemma hyps_E {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hnodd : n % 2 = 1) (hse : s % 2 = 0)
    (hto : t % 2 = 1) (hn : 7 ≤ n) (hsn : s < n) (hs1 : n < 2 * s) (ht1 : 3 * t < n) :
    s + 3 < n ∧ 3 ≤ t ∧ 3 * t + 2 ≤ n := by
  have h1 := t_ne_one hst hse hsn (by omega)
  refine ⟨?_, by omega, by omega⟩
  by_contra hc
  rcases (show s + 1 = n ∨ s + 3 = n by omega) with h | h
  · have A := add_eq_zero_of_eq_sub h
    have : ((t + 1 : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination (t : ZMod n) * A - hst
    rcases zero_or_self this (by omega) with h' | h' <;> omega
  · have A := add_eq_zero_of_eq_sub h
    have : ((3 * t + 1 : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination (t : ZMod n) * A - hst
    rcases zero_or_self this (by omega) with h' | h' <;> omega

/-- Side conditions of case `A` with `t < n/2`. -/
lemma hyps_A1 {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hse : s % 2 = 0) (hto : t % 2 = 1)
    (hn : 7 ≤ n) (hsn : s < n) : 3 ≤ t := by
  have := t_ne_one hst hse hsn (by omega); omega

/-- Side conditions of case `A` with `t > n/2` (and `s ≠ 2`). -/
lemma hyps_A2 {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hnodd : n % 2 = 1) (hse : s % 2 = 0)
    (hto : t % 2 = 1) (hs0 : 4 ≤ s) (hsn : s < n) (htn : t < n) (ht1 : n < 2 * t) :
    n + 3 ≤ 2 * t ∧ t + 2 ≤ n := by
  refine ⟨?_, by omega⟩
  by_contra hc
  have C : ((2 * t - 1 : ℕ) : ZMod n) = 0 := by
    rw [show 2 * t - 1 = n by omega]; exact ZMod.natCast_self n
  have C' : (2 * t : ZMod n) = 1 := by
    rw [Nat.cast_sub (by omega)] at C; push_cast at C; linear_combination C
  have : ((s + n - 2 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]
    linear_combination (-(s : ZMod n)) * C' + 2 * hst
  rcases zero_or_self this (by omega) with h' | h' <;> omega

/-- Side condition of case `C` with `s = 2`. -/
lemma hyps_C2 {t : ℕ} (hst : ((2 : ℕ) : ZMod n) * t = 1) (hto : t % 2 = 1)
    (htn : t < n) : 2 * t = n + 1 := by
  have : ((2 * t - 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (by omega)]; push_cast at hst ⊢
    linear_combination hst
  rcases zero_or_self this (by omega) with h' | h' <;> omega

/-- Side conditions of case `C` with `s, t > n/2`. -/
lemma hyps_Cbig {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hnodd : n % 2 = 1) (hse : s % 2 = 0)
    (hto : t % 2 = 1) (hsn : s < n) (htn : t < n) (hs1 : n < 2 * s) :
    s + 2 < n ∧ t + 2 < n := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    have A := add_eq_zero_of_eq_sub (show s + 1 = n by omega)
    have : ((t + 1 : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination (t : ZMod n) * A - hst
    rcases zero_or_self this (by omega) with h' | h' <;> omega
  · by_contra hc
    have A := add_eq_zero_of_eq_sub (show t + 2 = n by omega)
    have : ((2 * s + 1 : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination (s : ZMod n) * A - hst
    rcases zero_or_self this (by omega) with h' | h' <;> omega

end

end EcdCirculants
