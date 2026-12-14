import EcdCirculants.Straight

/-!
# The case table for two straight vertices (draft)
-/

namespace EcdCirculants

section

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 4000000 in
/-- Case `H`: `s > n/2`, `n/3 < t < n/2`; straight vertices `2, 2 + s` (in `a`-positions). -/
def colourH {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) (s t : ℕ) (hsab : (s : ZMod n) * a = b)
    (hst : (s : ZMod n) * t = 1)
    (hnodd : n % 2 = 1)
    (hse : s % 2 = 0)
    (hto : t % 2 = 1)
    (hs1 : n < 2 * s)
    (hs2 : s + 3 < n)
    (ht1 : n + 2 ≤ 3 * t)
    (ht2 : 2 * t + 2 ≤ n)
    : PairColouring n (a, b) {0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} := by
  classical
  have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
  refine straightColouringPos hab ua ub hua hub s t 2 (s + 2) (2 * t) (2 * t + 1) 0 0 1 0 hsab
    {2, s + 2} {3 * t - n, 2 * t} {(0, 0), (1, t), (s, 1), (s + 1, t + 1), (2, 2 * t), (s + 2, 2 * t + 1), (3, 3 * t - n), (s + 3, 3 * t - n + 1)} _ ?_ ?_ ?_ ?_ ?_
  · intro ij h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    · refine ⟨by omega, by omega, ?_⟩
      simp
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-1 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; ring
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-1 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-2 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-2 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      have e : ((3 * t - n : ℕ) : ZMod n) = 3 * t := by rw [Nat.cast_sub (by omega)]; push_cast; rw [hn0]; ring
      rw [e]; push_cast; linear_combination (-3 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      have e : ((3 * t - n + 1 : ℕ) : ZMod n) = 3 * t + 1 := by rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rw [hn0]; ring
      rw [e]; push_cast; linear_combination (-3 : ZMod n) * hst
  · intro ij h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    · have pI : prevPos n (0) = n - 1 := by simp [prevPos]
      have pJ : prevPos n (0) = n - 1 := by simp [prevPos]
      simp only [pI]
      have c0 : clsS s 2 (s + 2) 0 0 (0) = (2 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (n - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (0) = (2 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (n - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((0) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((n - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((0) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((n - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (1) = 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (t) = t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (1) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (1 - 1) = (2 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (t) = (2 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (t - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((1 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((t) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((t - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s) = s - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (1) = 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (s) = (2 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s - 1) = (1 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (1 - 1) = (2 : Fin 3) := by cls_tac
      have m0 : decide ((s) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((1 - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 1) = s + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (t + 1) = t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (s + 1) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s + 1 - 1) = (2 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (t + 1 - 1) = (2 : Fin 3) := by cls_tac
      have m0 : decide ((s + 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s + 1 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((t + 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((t + 1 - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (2) = 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t) = 2 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((2) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m1 : decide ((2 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((2 * t) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = true := by mem_tac
      have m3 : decide ((2 * t - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 2) = s + 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t + 1) = 2 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (s + 2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s + 2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t + 1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t + 1 - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((s + 2) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m1 : decide ((s + 2 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((2 * t + 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((2 * t + 1 - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = true := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (3) = 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t - n) = 3 * t - n - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((3) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((3 - 1) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m2 : decide ((3 * t - n) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = true := by mem_tac
      have m3 : decide ((3 * t - n - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 3) = s + 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t - n + 1) = 3 * t - n + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 2) 0 0 (s + 3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s + 3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n + 1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n + 1 - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((s + 3) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s + 3 - 1) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m2 : decide ((3 * t - n + 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((3 * t - n + 1 - 1) ∈ ({3 * t - n, 2 * t} : Finset ℕ)) = true := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
  · intro ij h h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at h2 ⊢
    · simp
    · simp
    · simp [hsab]
    · push_cast; rw [add_mul, hsab]; simp [add_comm]
    · have pI : prevPos n (2) = 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t) = 2 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 2) 0 0 (2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (s + 2) = s + 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t + 1) = 2 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 2) 0 0 (s + 2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s + 2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t + 1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (2 * t + 1 - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (3) = 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t - n) = 3 * t - n - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 2) 0 0 (3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (s + 3) = s + 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t - n + 1) = 3 * t - n + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 2) 0 0 (s + 3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 2) 0 0 (s + 3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n + 1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (2 * t + 1) 1 0 (3 * t - n + 1 - 1) = (0 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
  · intro k hk hf
    simp only [ForbA, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | (hf | hf) | (hf | hf)
    · obtain rfl : k = 0 := by omega
      exact ⟨0, by simp⟩
    · obtain rfl : k = 1 := by omega
      exact ⟨t, by simp⟩
    · obtain rfl : k = s := by omega
      exact ⟨1, by simp⟩
    · obtain rfl : k = s + 1 := by omega
      exact ⟨t + 1, by simp⟩
    · obtain rfl : k = 2 := by omega
      exact ⟨2 * t, by simp⟩
    · obtain rfl : k = s + 2 := by omega
      exact ⟨2 * t + 1, by simp⟩
    · obtain rfl : k = 2 := by omega
      exact ⟨2 * t, by simp⟩
    · obtain rfl : k = s + 2 := by omega
      exact ⟨2 * t + 1, by simp⟩
    · obtain rfl : k = 3 := by omega
      exact ⟨3 * t - n, by simp⟩
    · obtain rfl : k = s + 3 := by omega
      exact ⟨3 * t - n + 1, by simp⟩
  · intro k hk hf
    simp only [ForbA, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | (hf | hf) | (hf | hf)
    · obtain rfl : k = 0 := by omega
      exact ⟨0, by simp⟩
    · obtain rfl : k = 1 := by omega
      exact ⟨s, by simp⟩
    · obtain rfl : k = t := by omega
      exact ⟨1, by simp⟩
    · obtain rfl : k = t + 1 := by omega
      exact ⟨s + 1, by simp⟩
    · obtain rfl : k = 2 * t := by omega
      exact ⟨2, by simp⟩
    · obtain rfl : k = 2 * t + 1 := by omega
      exact ⟨s + 2, by simp⟩
    · obtain rfl : k = 3 * t - n := by omega
      exact ⟨3, by simp⟩
    · obtain rfl : k = 2 * t := by omega
      exact ⟨2, by simp⟩
    · obtain rfl : k = 3 * t - n + 1 := by omega
      exact ⟨s + 3, by simp⟩
    · obtain rfl : k = 2 * t + 1 := by omega
      exact ⟨s + 2, by simp⟩

set_option maxHeartbeats 4000000 in
/-- Case `E`: `s > n/2`, `t < n/3`; straight vertices `2, 3 + s` (diagonal). -/
def colourE {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) (s t : ℕ) (hsab : (s : ZMod n) * a = b)
    (hst : (s : ZMod n) * t = 1)
    (hnodd : n % 2 = 1)
    (hse : s % 2 = 0)
    (hto : t % 2 = 1)
    (hs1 : n < 2 * s)
    (hs2 : s + 3 < n)
    (ht0 : 3 ≤ t)
    (ht1 : 3 * t + 2 ≤ n)
    : PairColouring n (a, b) {0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} := by
  classical
  have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
  refine straightColouringPos hab ua ub hua hub s t 2 (s + 3) (2 * t) (3 * t + 1) 0 0 1 0 hsab
    {2, s + 2} {3 * t, 2 * t} {(0, 0), (1, t), (s, 1), (s + 1, t + 1), (2, 2 * t), (s + 3, 3 * t + 1), (3, 3 * t), (s + 2, 2 * t + 1)} _ ?_ ?_ ?_ ?_ ?_
  · intro ij h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    · refine ⟨by omega, by omega, ?_⟩
      simp
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-1 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; ring
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-1 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-2 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-3 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-3 : ZMod n) * hst
    · refine ⟨by omega, by omega, ?_⟩
      push_cast; linear_combination (-2 : ZMod n) * hst
  · intro ij h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    · have pI : prevPos n (0) = n - 1 := by simp [prevPos]
      have pJ : prevPos n (0) = n - 1 := by simp [prevPos]
      simp only [pI]
      have c0 : clsS s 2 (s + 3) 0 0 (0) = (2 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (n - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (0) = (2 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (n - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((0) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((n - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((0) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((n - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (1) = 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (t) = t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (1) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (1 - 1) = (2 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (t) = (2 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (t - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((1 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((t) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((t - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s) = s - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (1) = 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (s) = (2 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s - 1) = (1 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (1) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (1 - 1) = (2 : Fin 3) := by cls_tac
      have m0 : decide ((s) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((1 - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 1) = s + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (t + 1) = t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (s + 1) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s + 1 - 1) = (2 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (t + 1 - 1) = (2 : Fin 3) := by cls_tac
      have m0 : decide ((s + 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s + 1 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((t + 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((t + 1 - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (2) = 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t) = 2 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((2) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m1 : decide ((2 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((2 * t) ∈ ({3 * t, 2 * t} : Finset ℕ)) = true := by mem_tac
      have m3 : decide ((2 * t - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 3) = s + 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t + 1) = 3 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (s + 3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s + 3 - 1) = (1 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t + 1 - 1) = (0 : Fin 3) := by cls_tac
      have m0 : decide ((s + 3) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((s + 3 - 1) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m2 : decide ((3 * t + 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((3 * t + 1 - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = true := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (3) = 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t) = 3 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((3) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m1 : decide ((3 - 1) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m2 : decide ((3 * t) ∈ ({3 * t, 2 * t} : Finset ℕ)) = true := by mem_tac
      have m3 : decide ((3 * t - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
    · have pI : prevPos n (s + 2) = s + 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t + 1) = 2 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ]
      have c0 : clsS s 2 (s + 3) 0 0 (s + 2) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s + 2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t + 1 - 1) = (1 : Fin 3) := by cls_tac
      have m0 : decide ((s + 2) ∈ ({2, s + 2} : Finset ℕ)) = true := by mem_tac
      have m1 : decide ((s + 2 - 1) ∈ ({2, s + 2} : Finset ℕ)) = false := by mem_tac
      have m2 : decide ((2 * t + 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = false := by mem_tac
      have m3 : decide ((2 * t + 1 - 1) ∈ ({3 * t, 2 * t} : Finset ℕ)) = true := by mem_tac
      rw [c0, c1, c2, c3, m0, m1, m2, m3]; decide
  · intro ij h h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at h2 ⊢
    · simp
    · simp
    · simp [hsab]
    · push_cast; rw [add_mul, hsab]; simp [add_comm]
    · have pI : prevPos n (2) = 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t) = 2 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 3) 0 0 (2) = (0 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t) = (1 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (s + 3) = s + 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t + 1) = 3 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 3) 0 0 (s + 3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s + 3 - 1) = (1 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t + 1 - 1) = (0 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (3) = 3 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (3 * t) = 3 * t - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 3) 0 0 (3) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (3 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (3 * t - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
    · have pI : prevPos n (s + 2) = s + 2 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      have pJ : prevPos n (2 * t + 1) = 2 * t + 1 - 1 := by unfold prevPos; rw [if_neg (by omega)]
      simp only [pI, pJ] at h2
      have c0 : clsS s 2 (s + 3) 0 0 (s + 2) = (1 : Fin 3) := by cls_tac
      have c1 : clsS s 2 (s + 3) 0 0 (s + 2 - 1) = (0 : Fin 3) := by cls_tac
      have c2 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t + 1) = (0 : Fin 3) := by cls_tac
      have c3 : clsS t (2 * t) (3 * t + 1) 1 0 (2 * t + 1 - 1) = (1 : Fin 3) := by cls_tac
      rw [c0, c1, c2, c3] at h2; exact absurd h2 (by decide)
  · intro k hk hf
    simp only [ForbA, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | (hf | hf) | (hf | hf)
    · obtain rfl : k = 0 := by omega
      exact ⟨0, by simp⟩
    · obtain rfl : k = 1 := by omega
      exact ⟨t, by simp⟩
    · obtain rfl : k = s := by omega
      exact ⟨1, by simp⟩
    · obtain rfl : k = s + 1 := by omega
      exact ⟨t + 1, by simp⟩
    · obtain rfl : k = 2 := by omega
      exact ⟨2 * t, by simp⟩
    · obtain rfl : k = s + 3 := by omega
      exact ⟨3 * t + 1, by simp⟩
    · obtain rfl : k = 2 := by omega
      exact ⟨2 * t, by simp⟩
    · obtain rfl : k = s + 2 := by omega
      exact ⟨2 * t + 1, by simp⟩
    · obtain rfl : k = 3 := by omega
      exact ⟨3 * t, by simp⟩
    · obtain rfl : k = s + 3 := by omega
      exact ⟨3 * t + 1, by simp⟩
  · intro k hk hf
    simp only [ForbA, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with hf | hf | hf | hf | hf | hf | (hf | hf) | (hf | hf)
    · obtain rfl : k = 0 := by omega
      exact ⟨0, by simp⟩
    · obtain rfl : k = 1 := by omega
      exact ⟨s, by simp⟩
    · obtain rfl : k = t := by omega
      exact ⟨1, by simp⟩
    · obtain rfl : k = t + 1 := by omega
      exact ⟨s + 1, by simp⟩
    · obtain rfl : k = 2 * t := by omega
      exact ⟨2, by simp⟩
    · obtain rfl : k = 3 * t + 1 := by omega
      exact ⟨s + 3, by simp⟩
    · obtain rfl : k = 3 * t := by omega
      exact ⟨3, by simp⟩
    · obtain rfl : k = 2 * t := by omega
      exact ⟨2, by simp⟩
    · obtain rfl : k = 3 * t + 1 := by omega
      exact ⟨s + 3, by simp⟩
    · obtain rfl : k = 2 * t + 1 := by omega
      exact ⟨s + 2, by simp⟩


end

end EcdCirculants
