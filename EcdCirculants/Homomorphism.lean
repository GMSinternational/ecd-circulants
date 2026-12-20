import EcdCirculants.Circulant
import Mathlib.Data.Finset.Sort

/-!
# Theorem 1: circulants admitting a homomorphism onto `ℤ/(2r+1)`

Let `n` be odd, let `J` be a set of `2r` jumps (`0 < j < n/2`), and suppose `2r + 1 ∣ n` and
that every jump is congruent to `u` or `-u` modulo `2r + 1` for some `u` coprime to `2r + 1`.
Then the `4r`-regular circulant `C_n(J)` has ecd index `2r + 1`, as predicted by Conjecture 5 of
Diko–Mazák.

Proof idea: let `φ : ℤ/n → ℤ/(2r+1)`, `φ(v) = u⁻¹ v`.  Number the jumps `j_0 < … < j_{2r-1}` and
pair `j_{2p}` with `j_{2p+1}`.  The forward edge `{v, v + j}` of the jump at position `i` gets
class `φ(v) + 2⌊i/2⌋ + [φ(j) = 1]` and bit `i mod 2`.  At every vertex the two jumps of pair `p`
then occupy exactly the classes `φ(v) + 2p` and `φ(v) + 2p + 1`, one edge of each jump in each
class, so every class is met by zero or two edges with different bits.
-/

namespace EcdCirculants

open SimpleGraph

section

variable {K : ℕ}

/-- In `ZMod K`, a sum `x + a` determines `a < K`. -/
lemma natCast_add_inj {x : ZMod K} {a b : ℕ} (ha : a < K) (hb : b < K)
    (h : x + (a : ZMod K) = x + b) : a = b :=
  natCast_inj_of_lt ha hb (add_left_cancel h)

end

/-- **Theorem 1.** Let `n` be odd and `J` a set of `2r ≥ 2` jumps with `0 < j < n/2`. If
`2r + 1` divides `n` and there is `u` coprime to `2r + 1` such that every jump is congruent to `u`
or `-u` modulo `2r + 1`, then `C_n(J)` has ecd index `2r + 1`. This also holds for disconnected
circulants.

**定理1。** `n` を奇数とし、`J` を `0 < j < n/2` を満たす `2r ≥ 2` 個のジャンプの集合とする。
`2r + 1` が `n` を割り、`2r + 1` と互いに素な `u` があって、どのジャンプも `2r + 1` を法として
`u` か `-u` に合同なら、`C_n(J)` の ecd 指数は `2r + 1` である。連結でない巡回グラフにも成り立つ。 -/
theorem ecdIndexEq_of_hom {n r : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J) (hcard : J.card = 2 * r)
    (hr : 1 ≤ r) (hk : 2 * r + 1 ∣ n) {u : ℕ} (hu : Nat.Coprime u (2 * r + 1))
    (hJu : ∀ j ∈ J, (j : ZMod (2 * r + 1)) = u ∨ (j : ZMod (2 * r + 1)) = -u) :
    EcdIndexEq (C n J) (2 * r + 1) := by
  classical
  have : NeZero n := ⟨fun h => by subst h; exact (Nat.not_odd_zero hJ.odd)⟩
  have hK : 2 * r + 1 = J.card + 1 := by lia
  rw [hK] at hk hu hJu ⊢
  set K := J.card + 1 with hKdef
  -- the homomorphism `φ` and the inverse of `u`
  let φ : ZMod n →+* ZMod K := ZMod.castHom hk (ZMod K)
  let w : ZMod K := (u : ZMod K)⁻¹
  have hwu : (u : ZMod K) * w = 1 := ZMod.coe_mul_inv_eq_one u hu
  -- the sign of a jump
  let ε : ℕ → ZMod K := fun j => w * (j : ZMod K)
  have hε : ∀ j ∈ J, ε j = 1 ∨ ε j = -1 := by
    intro j hj
    rcases hJu j hj with h | h
    · left; simp only [ε, h]; rw [mul_comm]; exact hwu
    · right; simp only [ε, h]; rw [mul_neg, mul_comm, hwu]
  let s : ℕ → Bool := fun j => decide (ε j = 1)
  -- positions of the jumps
  let e := J.orderIsoOfFin rfl
  let idx : ℕ → ℕ := fun j => if hj : j ∈ J then (e.symm ⟨j, hj⟩ : Fin J.card).val else 0
  have hidx_lt : ∀ j ∈ J, idx j < J.card := by
    intro j hj; simp only [idx, dif_pos hj]; exact (e.symm ⟨j, hj⟩).2
  have hidx_inj : ∀ j ∈ J, ∀ j' ∈ J, idx j = idx j' → j = j' := by
    intro j hj j' hj' h
    simp only [idx, dif_pos hj, dif_pos hj'] at h
    have := e.symm.injective (Fin.ext h)
    simpa using this
  have hidx_surj : ∀ i < J.card, ∃ j ∈ J, idx j = i := by
    intro i hi
    refine ⟨(e ⟨i, hi⟩ : ℕ), (e ⟨i, hi⟩).2, ?_⟩
    simp only [idx, dif_pos (e ⟨i, hi⟩).2]
    simp
  -- the colouring
  let β : ℕ → ℕ := fun j => 2 * (idx j / 2) + (if s j then 1 else 0)
  let clsZ : ℕ → ZMod n → ZMod K := fun j v => w * φ v + (β j : ZMod K)
  let g : ℕ → ZMod n → Fin K × Bool := fun j v => (clsZ j v, decide (idx j % 2 = 1))
  have hg1 : ∀ v (h : HalfEdge J), ((hcol g v h).1 : ZMod K) = hcol clsZ v h := by
    rintro v ⟨j, σ⟩; cases σ <;> rfl
  -- the class seen along a half-edge
  let N : HalfEdge J → ℕ := fun h => 2 * (idx h.1 / 2) + (if h.2 = s h.1 then 1 else 0)
  have hN_lt : ∀ h : HalfEdge J, N h < K := by
    intro h
    have := hidx_lt h.1 h.1.2
    have hc : J.card % 2 = 0 := by lia
    simp only [N, hKdef]
    split_ifs <;> lia
  have hcls : ∀ v (h : HalfEdge J), hcol clsZ v h = w * φ v + (N h : ZMod K) := by
    rintro v ⟨⟨j, hj⟩, σ⟩
    have hφj : φ (j : ZMod n) = (j : ZMod K) := map_natCast φ j
    rcases hε j hj with h1 | h1
    · have hs : s j = true := by simp [s, h1]
      cases σ
      · simp only [hcol, clsZ, N, β, hs, Bool.false_eq_true, ↓reduceIte, map_sub, hφj]
        have : w * (j : ZMod K) = 1 := h1
        push_cast
        linear_combination -this
      · simp only [hcol, clsZ, N, β, hs, ↓reduceIte]
    · have hs : s j = false := by
        simp only [s, decide_eq_false_iff_not, h1]
        intro h2
        have : (2 : ZMod K) = 0 := by linear_combination -h2
        have h2K : ((2 : ℕ) : ZMod K) = 0 := by exact_mod_cast this
        rw [ZMod.natCast_eq_zero_iff] at h2K
        have := Nat.le_of_dvd (by lia) h2K
        have := Finset.card_pos.mpr ⟨j, hj⟩
        have hc : J.card % 2 = 0 := by lia
        lia
      cases σ
      · simp only [hcol, clsZ, N, β, hs, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, map_sub, hφj]
        have : w * (j : ZMod K) = -1 := h1
        push_cast
        linear_combination -this
      · simp only [hcol, clsZ, N, β, hs, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          add_zero]
  have hbit : ∀ v (h : HalfEdge J), (hcol g v h).2 = decide (idx h.1 % 2 = 1) := by
    rintro v ⟨j, σ⟩
    cases σ <;> rfl
  have hcls_eq : ∀ v (h h' : HalfEdge J), (hcol g v h).1 = (hcol g v h').1 ↔ N h = N h' := by
    intro v h h'
    have e1 := hg1 v h
    have e2 := hg1 v h'
    rw [hcls] at e1 e2
    constructor
    · intro heq
      have heq' : ((hcol g v h).1 : ZMod K) = (hcol g v h').1 := heq
      rw [e1, e2] at heq'
      exact natCast_add_inj (hN_lt h) (hN_lt h') heq'
    · intro heq
      have : ((hcol g v h).1 : ZMod K) = (hcol g v h').1 := by rw [e1, e2, heq]
      exact this
  refine ecdIndexEq_of_local hJ ?_ g ?_ ?_
  · rw [← Finset.card_pos]; lia
  · -- partner: the other jump of the same pair
    rintro v ⟨⟨j, hj⟩, σ⟩
    have hi := hidx_lt j hj
    have hc : J.card % 2 = 0 := by lia
    obtain ⟨j', hj', hidx'⟩ :=
      hidx_surj (if idx j % 2 = 0 then idx j + 1 else idx j - 1) (by split_ifs <;> lia)
    have hne : j' ≠ j := by
      intro h; subst h; split_ifs at hidx' <;> lia
    let σ' : Bool := if σ = s j then s j' else !s j'
    refine ⟨(⟨j', hj'⟩, σ'), fun h => hne (congrArg Subtype.val (congrArg Prod.fst h)), ?_⟩
    rw [hcls_eq]
    simp only [N, hidx', σ']
    by_cases hσ : σ = s j
    · simp only [hσ, ↓reduceIte]
      split_ifs <;> lia
    · simp only [hσ, ↓reduceIte]
      cases s j' <;> simp <;> split_ifs <;> lia
  · -- distinct bits within a class
    rintro v ⟨⟨j, hj⟩, σ⟩ ⟨⟨j', hj'⟩, σ'⟩ hne hc
    rw [hcls_eq] at hc
    rw [hbit, hbit]
    simp only [N] at hc
    by_cases hjj : j = j'
    · subst hjj
      exfalso
      apply hne
      cases σ <;> cases σ' <;> cases h3 : s j <;> simp only [h3, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte] at hc <;> first | rfl | lia
    · have hii : idx j ≠ idx j' := fun h => hjj (hidx_inj j hj j' hj' h)
      have : idx j % 2 ≠ idx j' % 2 := by split_ifs at hc <;> lia
      simp only [ne_eq, decide_eq_decide]
      lia

end EcdCirculants
