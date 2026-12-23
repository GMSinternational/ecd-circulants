import EcdCirculants.LiftMain

/-!
# Colourings pulled back from a quotient

If `d ∣ n`, reduction `ℤ_n → ℤ_d` sends the edges of the jump `j` in `ℤ_n` to the edges of the
residue of `j` in `ℤ_d`.  A local colouring of a pair of jumps on `ℤ_d` therefore pulls back to
one on `ℤ_n` (`PairColouring.pullback`).  If both pairs of jumps have colourings over the same
`ℤ_d` with disjoint supports of class `2`, the ecd index is `5` (`ecdIndexEq_two_of_quotient`).
The two pairs may agree modulo `d`.  This is the last step of Lemma 2 in `docs/r2/`.
-/

namespace EcdCirculants

/-- What is seen at `w` after pulling back is what `F` shows at the residue of `w`. -/
lemma hc_pullback {n d a b a' b' : ℕ} (hd : d ∣ n) {X : Type*} (f : ℕ → ZMod d → X)
    (hab' : a' ≠ b') (ha : (a' : ZMod d) = a) (hb : (b' : ZMod d) = b) (w : ZMod n) (j : ℕ)
    (σ : Bool) (hj : j = a' ∨ j = b') :
    hc (fun j w => f (if j = a' then a else b) (ZMod.castHom hd (ZMod d) w)) w j σ =
      hc f (ZMod.castHom hd (ZMod d) w) (if j = a' then a else b) σ := by
  rcases hj with rfl | rfl <;> cases σ <;>
    simp only [hc, Bool.false_eq_true, if_false, if_true, map_sub, map_natCast, ha, hb,
      if_neg (Ne.symm hab')]

/-- Pull a pair colouring back along `ℤ_n → ℤ_d`, `d ∣ n`. The jumps `a', b'` on `ℤ_n` only have
to agree modulo `d` with the jumps `a, b` of the given colouring. -/
def PairColouring.pullback {n d a b a' b' : ℕ} [NeZero n] (hd : d ∣ n) {S : Finset (ZMod d)}
    (F : PairColouring d (a, b) S) (hab : a ≠ b) (hab' : a' ≠ b')
    (ha : (a' : ZMod d) = a) (hb : (b' : ZMod d) = b) :
    PairColouring n (a', b')
      (Finset.univ.filter fun w : ZMod n => ZMod.castHom hd (ZMod d) w ∈ S) where
  f := fun j w => F.f (if j = a' then a else b) (ZMod.castHom hd (ZMod d) w)
  partner := fun w j σ hj => by
    have hk : (if j = a' then a else b) = a ∨ (if j = a' then a else b) = b := by
      split <;> simp
    obtain ⟨k, σ', hk', hne, hcl⟩ := F.partner (ZMod.castHom hd (ZMod d) w) _ σ hk
    refine ⟨if k = a then a' else b', σ', by split <;> simp, ?_, ?_⟩
    · intro he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      refine hne (Prod.ext ?_ h2)
      rcases hk' with rfl | rfl <;> subst h1 <;> simp [Ne.symm hab, Ne.symm hab']
    · have hκ : (if (if k = a then a' else b') = a' then a else b) = k := by
        rcases hk' with rfl | rfl <;> simp [Ne.symm hab, Ne.symm hab']
      rw [hc_pullback hd F.f hab' ha hb w _ σ' (by split <;> simp),
        hc_pullback hd F.f hab' ha hb w j σ hj, hκ]
      exact hcl
  distinct := fun w j j' σ σ' hj hj' hne hcl => by
    rw [hc_pullback hd F.f hab' ha hb w j σ hj, hc_pullback hd F.f hab' ha hb w j' σ' hj']
      at hcl ⊢
    refine F.distinct _ _ _ σ σ' (by split <;> simp) (by split <;> simp) (fun he => hne ?_) hcl
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    refine Prod.ext ?_ h2
    rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp_all [Ne.symm hab, Ne.symm hab']
  support := fun w j σ hj h2 => by
    rw [hc_pullback hd F.f hab' ha hb w j σ hj] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.support _ _ σ (by split <;> simp) h2⟩

/-- **Two pairs coloured over a quotient.** Let `d ∣ n`. If the pairs `(a, b)` and `(p, q)` have
local 3-colourings over `ℤ_d` whose classes 2 lie in disjoint sets, and the four jumps of `C_n`
agree modulo `d` with `a, b, p, q`, then `C_n(a', b', p', q')` has ecd index 5.

**商の上で彩色した2つの対。** `d ∣ n` とする。対 `(a, b)` と `(p, q)` に、類2が互いに交わらない
集合に収まる `ℤ_d` 上の局所的な3色の彩色があり、`C_n` の4つのジャンプが `d` を法として
`a, b, p, q` と等しいなら、`C_n(a', b', p', q')` の ecd 指数は5である。 -/
theorem ecdIndexEq_two_of_quotient {n d a b p q a' b' p' q' : ℕ} [NeZero n] (hd : d ∣ n)
    {S T : Finset (ZMod d)} (F : PairColouring d (a, b) S) (G : PairColouring d (p, q) T)
    (hST : Disjoint S T) (hab : a ≠ b) (hpq : p ≠ q)
    (ha : (a' : ZMod d) = a) (hb : (b' : ZMod d) = b)
    (hp : (p' : ZMod d) = p) (hq : (q' : ZMod d) = q)
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))
    (hJ : GoodJumps n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))) :
    EcdIndexEq (C n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1
      else (![(a', b'), (p', q')] x.1).2))) 5 := by
  classical
  have hab' : a' ≠ b' := fun h => by
    have := @hinj (0, true) (0, false) (by simpa using h)
    simp at this
  have hpq' : p' ≠ q' := fun h => by
    have := @hinj (1, true) (1, false) (by simpa using h)
    simp at this
  let P : Fin 2 → ℕ × ℕ := ![(a', b'), (p', q')]
  let U : Fin 2 → Finset (ZMod n) :=
    ![Finset.univ.filter fun w : ZMod n => ZMod.castHom hd (ZMod d) w ∈ S,
      Finset.univ.filter fun w : ZMod n => ZMod.castHom hd (ZMod d) w ∈ T]
  let H : ∀ i, PairColouring n (P i) (U i) :=
    Fin.cases (F.pullback hd hab hab' ha hb)
      (Fin.cases (G.pullback hd hpq hpq' hp hq) (fun i => i.elim0))
  have key : ∀ v : ZMod n, v ∈ U 0 → v ∉ U 1 := fun v hv hv' =>
    Finset.disjoint_left.mp hST (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have h := ecdIndexEq_merge (r := 2) (by norm_num) P U H 0 hinj hJ (by
    intro i i' hii v hv hv'
    simp only [Pi.zero_apply, sub_zero] at hv hv'
    fin_cases i <;> fin_cases i'
    · exact hii rfl
    · exact key v hv hv'
    · exact key v hv' hv
    · exact hii rfl)
  simpa using h

end EcdCirculants
