import EcdCirculants.StraightCases
import EcdCirculants.StraightA
import EcdCirculants.StraightC
import EcdCirculants.StraightHyps

/-!
# Pairs whose two ratios have different parities (draft)
-/

namespace EcdCirculants

section

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- `3 t ≢ 0` for a unit `t` when `n ≥ 7`. -/
lemma three_t_ne {s t : ℕ} (hst : (s : ZMod n) * t = 1) (hn : 7 ≤ n) : 3 * t ≠ n := by
  intro h
  have h3 : ((3 : ℕ) : ZMod n) = 0 := by
    calc ((3 : ℕ) : ZMod n) = 3 * ((s : ZMod n) * t) := by rw [hst]; simp
      _ = s * ((3 * t : ℕ) : ZMod n) := by push_cast; ring
      _ = 0 := by rw [h, ZMod.natCast_self, mul_zero]
  rcases zero_or_self h3 (by omega) with h' | h' <;> omega

/-- **The case table.** For `s` even and `t` odd (`s t ≡ 1`), a pair colouring whose class `2` is
the square. -/
noncomputable def colourEvenOdd {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ)
    (hua : (ua : ZMod n) = a) (hub : (ub : ZMod n) = b) (s t : ℕ) (hsab : (s : ZMod n) * a = b)
    (hst : (s : ZMod n) * t = 1) (hn : 7 ≤ n) (hnodd : n % 2 = 1) (hs2 : 2 ≤ s) (hsn : s < n)
    (htn : t < n) (hse : s % 2 = 0) (hto : t % 2 = 1) :
    PairColouring n (a, b) {0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} :=
  if h2 : s = 2 then
    colourC2 hab ua ub hua hub s t hsab hst hnodd h2 hse hto hn
      (hyps_C2 (by rw [← h2]; exact hst) hto htn)
  else if hA : 2 * s < n then
    if hA1 : 2 * t < n then
      colourA1 hab ua ub hua hub s t hsab hst hnodd hse hto (by omega) hA
        (hyps_A1 hst hse hto hn hsn) hA1
    else
      have := hyps_A2 hst hnodd hse hto (by omega) hsn htn (by omega)
      colourA2 hab ua ub hua hub s t hsab hst hnodd hse hto (by omega) hA this.1 this.2
  else if hC : n < 2 * t then
    have := hyps_Cbig hst hnodd hse hto hsn htn (by omega)
    colourCbig hab ua ub hua hub s t hsab hst hnodd hse hto (by omega) this.1 hC this.2
  else if hH : n < 3 * t then
    have := hyps_H hst hnodd hse hto hsn (by omega) hH (by omega)
    colourH hab ua ub hua hub s t hsab hst hnodd hse hto (by omega) this.1 this.2.1 this.2.2
  else
    have h3 := three_t_ne hst hn
    have := hyps_E hst hnodd hse hto hn hsn (by omega) (by omega)
    colourE hab ua ub hua hub s t hsab hst hnodd hse hto (by omega) this.1 this.2.1 this.2.2


/-- `pos ua b * pos ub a ≡ 1`. -/
lemma pos_mul_pos (ua ub : (ZMod n)ˣ) (a b : ZMod n) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) : ((pos ua b : ℕ) : ZMod n) * (pos ub a : ℕ) = 1 := by
  have e1 := natCast_pos_mul ua b
  have e2 := natCast_pos_mul ub a
  rw [hua] at e1; rw [hub] at e2
  calc ((pos ua b : ℕ) : ZMod n) * (pos ub a : ℕ)
      = ((pos ua b : ℕ) : ZMod n) * (pos ub a : ℕ) * ((ub : ZMod n) * ((ub⁻¹ : (ZMod n)ˣ) : ZMod n)) := by
        simp
    _ = ((pos ua b : ℕ) : ZMod n) * (((pos ub a : ℕ) : ZMod n) * ub) * ((ub⁻¹ : (ZMod n)ˣ) : ZMod n) := by
        ring
    _ = 1 := by rw [hub, e2, e1, ← hub]; simp

/-- A pair colouring for any pair of distinct units `0 < a, b < n/2` (`n ≥ 7` odd), whatever the
parities of `b a⁻¹` and `a b⁻¹`. -/
noncomputable def colourPair {a b : ℕ} (hab : a ≠ b) (ua ub : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (hub : (ub : ZMod n) = b) (ha : 0 < a) (ha2 : 2 * a < n) (hb : 0 < b) (hb2 : 2 * b < n)
    (hn : 7 ≤ n) (hnodd : n % 2 = 1) :
    PairColouring n (a, b) {0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} :=
  have rA := pos_range ua hua ha ha2 hb hb2 hab
  have rB := pos_range ub hub hb hb2 ha ha2 (Ne.symm hab)
  have hst := pos_mul_pos ua ub (a : ZMod n) (b : ZMod n) hua hub
  have hts := pos_mul_pos ub ua (b : ZMod n) (a : ZMod n) hub hua
  if hpar : pos ua b % 2 = pos ub a % 2 then
    t19Colouring hab ua ub hua hub rA.1 rA.2 rB.1 rB.2 hpar
  else if he : pos ua b % 2 = 0 then
    colourEvenOdd hab ua ub hua hub (pos ua b) (pos ub a) (by rw [← hua]; exact natCast_pos_mul ua _)
      hst hn hnodd rA.1 (pos_lt _ _) (pos_lt _ _) he (by omega)
  else
    have F := colourEvenOdd (Ne.symm hab) ub ua hub hua (pos ub a) (pos ua b)
      (by rw [← hub]; exact natCast_pos_mul ub _) hts hn hnodd rB.1 (pos_lt _ _) (pos_lt _ _)
      (by omega) (by omega)
    have hS : ({0, (b : ZMod n), (b : ZMod n) + a, (a : ZMod n)} : Finset (ZMod n)) =
        {0, (a : ZMod n), (a : ZMod n) + b, (b : ZMod n)} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, add_comm (b : ZMod n)]; tauto
    hS ▸ F.swap


/-- **Theorem 3 without the parity condition.** If the `2r` jumps of `C_n(J)` split into `r`
pairs of units modulo `n`, `n ≥ 7` and `16 (r - 1) < n`, then `C_n(J)` has ecd index `2r + 1`.
This is Theorem 4 of the README.

**定理4（定理3から偶奇の条件を外したもの）。** `C_n(J)` の `2r` 個のジャンプが、`n` を法として
可逆な数の対に `r` 組に分かれ、`n ≥ 7` かつ `16 (r - 1) < n` なら、`C_n(J)` の ecd 指数は
`2r + 1` である。 -/
theorem ecdIndexEq_of_unit_pairs {r : ℕ} (hr : 1 ≤ r) (P : Fin r → ℕ × ℕ)
    (hinj : Function.Injective (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))
    (hJ : GoodJumps n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)))
    (hcop : ∀ i, (P i).1.Coprime n ∧ (P i).2.Coprime n)
    (hn : 7 ≤ n) (hbig : 16 * (r - 1) < n) :
    EcdIndexEq (C n (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2))) (2 * r + 1) := by
  classical
  have hnodd : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  let ua : Fin r → (ZMod n)ˣ := fun i => ZMod.unitOfCoprime _ (hcop i).1
  let ub : Fin r → (ZMod n)ˣ := fun i => ZMod.unitOfCoprime _ (hcop i).2
  have hua : ∀ i, ((ua i : (ZMod n)ˣ) : ZMod n) = (P i).1 := fun i => rfl
  have hub : ∀ i, ((ub i : (ZMod n)ˣ) : ZMod n) = (P i).2 := fun i => rfl
  have hmem : ∀ x : Fin r × Bool, (if x.2 then (P x.1).1 else (P x.1).2) ∈ (Finset.univ.image
      (fun x : Fin r × Bool => if x.2 then (P x.1).1 else (P x.1).2)) :=
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hA : ∀ i, 0 < (P i).1 ∧ 2 * (P i).1 < n := fun i =>
    ⟨hJ.pos _ (by simpa using hmem (i, true)), hJ.lt _ (by simpa using hmem (i, true))⟩
  have hB : ∀ i, 0 < (P i).2 ∧ 2 * (P i).2 < n := fun i =>
    ⟨hJ.pos _ (by simpa using hmem (i, false)), hJ.lt _ (by simpa using hmem (i, false))⟩
  have hab : ∀ i, (P i).1 ≠ (P i).2 := fun i h => by
    have := hinj (a₁ := (i, true)) (a₂ := (i, false)) (by simpa using h)
    simp at this
  let F : ∀ i, PairColouring n (P i) {0, ((P i).1 : ZMod n), ((P i).1 : ZMod n) + (P i).2,
      ((P i).2 : ZMod n)} := fun i =>
    colourPair (hab i) (ua i) (ub i) (hua i) (hub i) (hA i).1 (hA i).2 (hB i).1 (hB i).2 hn hnodd
  obtain ⟨t, ht⟩ := exists_disjoint_translates (c := 4)
    (fun i => ({0, ((P i).1 : ZMod n), ((P i).1 : ZMod n) + (P i).2, ((P i).2 : ZMod n)} :
      Finset (ZMod n)))
    (fun i => by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp)
    (by lia)
  exact ecdIndexEq_merge hr P _ F t hinj hJ ht

end

end EcdCirculants
