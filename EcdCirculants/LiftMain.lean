import EcdCirculants.Lift
import EcdCirculants.Merge
import Mathlib.Data.Fin.VecNotation
import EcdCirculants.TwistedMain

/-!
# Two pairs, one of them disconnected

Let `n = g m`.  Suppose the pair `(a, b)` has a pair colouring with class `2` in `S₀`, and
`C_m(a', b')` has one with class `2` in `S₁`.  If every copy `i` (vertices `≡ i mod g`) meets
`S₀` in fewer than `m / |S₁|` positions, then the copies of the second colouring can be
translated so that the two classes `2` are disjoint (`exists_lift_avoid`), and
`C_n(a, b, g a', g b')` has ecd index `5`.
-/

namespace EcdCirculants

/-- **One pair and one disconnected pair.** Let `n = g m`. If the pair `(a, b)` has a local
3-colouring with class 2 in `S₀`, `C_m(a', b')` has one with class 2 in `S₁`, and every residue
class mod `g` meets `S₀` in fewer than `m / |S₁|` points, then `C_n(a, b, g a', g b')` has ecd
index 5.

**一つの対と一つの連結でない対。** `n = g m` とする。対 `(a, b)` に類2が `S₀` に収まる局所的な
3色の彩色があり、`C_m(a', b')` に類2が `S₁` に収まる彩色があり、`g` を法とするどの剰余類も
`S₀` と交わる点の数が `m / |S₁|` より少ないなら、`C_n(a, b, g a', g b')` の ecd 指数は5である。 -/
theorem ecdIndexEq_two_of_lift {g m : ℕ} [NeZero m] [NeZero (g * m)] (hg : 0 < g)
    {a b a' b' : ℕ} (hab' : a' ≠ b') {S₀ : Finset (ZMod (g * m))}
    (F₀ : PairColouring (g * m) (a, b) S₀) {S₁ : Finset (ZMod m)}
    (F₁ : PairColouring m (a', b') S₁)
    (hA : ∀ i, ((S₀.filter fun w => liftIdx g m w = i).image (liftPos g m)).card * S₁.card < m)
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))
    (hJ : GoodJumps (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))) :
    EcdIndexEq (C (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1
      else (![(a, b), (g * a', g * b')] x.1).2))) 5 := by
  classical
  obtain ⟨S', hS', ⟨F'⟩⟩ := exists_lift_avoid hg hab' F₁ S₀ hA
  let P : Fin 2 → ℕ × ℕ := ![(a, b), (g * a', g * b')]
  let S : Fin 2 → Finset (ZMod (g * m)) := ![S₀, S']
  let F : ∀ i, PairColouring (g * m) (P i) (S i) :=
    Fin.cases F₀ (Fin.cases F' (fun i => i.elim0))
  have h := ecdIndexEq_merge (r := 2) (by norm_num) P S F 0 hinj hJ (by
    intro i i' hii v hv hv'
    simp only [Pi.zero_apply, sub_zero] at hv hv'
    fin_cases i <;> fin_cases i'
    · exact hii rfl
    · exact hS' v hv hv'
    · exact hS' v hv' hv
    · exact hii rfl)
  simpa using h

/-- Exact version of `exists_lift_avoid`: each copy has a translate of `S` missing its part of
`A`. -/
theorem exists_lift_avoid_exact {g m : ℕ} [NeZero m] [NeZero (g * m)] (hg : 0 < g) {a b : ℕ}
    (hab : a ≠ b) {S : Finset (ZMod m)} (F : PairColouring m (a, b) S)
    (A : Finset (ZMod (g * m)))
    (hA : ∀ i, ∃ t : ZMod m, ∀ z ∈ S, z + t ∉ (A.filter fun w => liftIdx g m w = i).image
      (liftPos g m)) :
    ∃ S' : Finset (ZMod (g * m)), (∀ w ∈ A, w ∉ S') ∧
      Nonempty (PairColouring (g * m) (g * a, g * b) S') := by
  classical
  choose t ht using hA
  refine ⟨_, ?_, ⟨PairColouring.lift hg (fun i => S.image (· + t i))
    (fun i => F.translate hab (t i))⟩⟩
  intro w hw hw'
  obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw').2
  refine ht (liftIdx g m w) z hz ?_
  rw [hzw]
  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, rfl⟩, rfl⟩

/-- `ecdIndexEq_two_of_lift` with exact avoidance in each copy: it suffices that in each copy some
translate of the class 2 of `C_m(a', b')` misses the class 2 of the first pair.

`ecdIndexEq_two_of_lift` を写しごとに確かめる形にしたもの。各写しで、`C_m(a', b')` の類2を
ある平行移動で動かして、最初の対の類2を避けられればよい。 -/
theorem ecdIndexEq_two_of_lift_exact {g m : ℕ} [NeZero m] [NeZero (g * m)] (hg : 0 < g)
    {a b a' b' : ℕ} (hab' : a' ≠ b') {S₀ : Finset (ZMod (g * m))}
    (F₀ : PairColouring (g * m) (a, b) S₀) {S₁ : Finset (ZMod m)}
    (F₁ : PairColouring m (a', b') S₁)
    (hA : ∀ i, ∃ t : ZMod m, ∀ z ∈ S₁, z + t ∉ (S₀.filter fun w => liftIdx g m w = i).image
      (liftPos g m))
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))
    (hJ : GoodJumps (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))) :
    EcdIndexEq (C (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1
      else (![(a, b), (g * a', g * b')] x.1).2))) 5 := by
  classical
  obtain ⟨S', hS', ⟨F'⟩⟩ := exists_lift_avoid_exact hg hab' F₁ S₀ hA
  let P : Fin 2 → ℕ × ℕ := ![(a, b), (g * a', g * b')]
  let S : Fin 2 → Finset (ZMod (g * m)) := ![S₀, S']
  let F : ∀ i, PairColouring (g * m) (P i) (S i) :=
    Fin.cases F₀ (Fin.cases F' (fun i => i.elim0))
  have h := ecdIndexEq_merge (r := 2) (by norm_num) P S F 0 hinj hJ (by
    intro i i' hii v hv hv'
    simp only [Pi.zero_apply, sub_zero] at hv hv'
    fin_cases i <;> fin_cases i'
    · exact hii rfl
    · exact hS' v hv hv'
    · exact hS' v hv' hv
    · exact hii rfl)
  simpa using h

/-- **A small pair and a disconnected pair of units.** If `(a, b)` has a pair colouring with class
`2` on a set `S₀` with `4 |S₀| < m`, and `a'`, `b'` are units mod `m`, then
`C_{g m}(a, b, g a', g b')` has ecd index `5`. -/
theorem ecdIndexEq_two_of_unit_lift {g m : ℕ} [NeZero m] [NeZero (g * m)] (hg : 0 < g)
    {a b a' b' : ℕ} (hab' : a' ≠ b') (hm : 7 ≤ m) (hmo : m % 2 = 1)
    (ha' : Nat.Coprime a' m) (hb' : Nat.Coprime b' m)
    (ha1 : 0 < a') (ha2 : 2 * a' < m) (hb1 : 0 < b') (hb2 : 2 * b' < m)
    (hS : ∃ S₀ : Finset (ZMod (g * m)), S₀.card * 4 < m ∧
      Nonempty (PairColouring (g * m) (a, b) S₀))
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))
    (hJ : GoodJumps (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))) :
    EcdIndexEq (C (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1
      else (![(a, b), (g * a', g * b')] x.1).2))) 5 := by
  classical
  obtain ⟨S₀, hS₀, ⟨F₀⟩⟩ := hS
  have F₁ := colourPair (n := m) hab' (ZMod.unitOfCoprime a' ha') (ZMod.unitOfCoprime b' hb')
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _) ha1 ha2 hb1 hb2 hm hmo
  refine ecdIndexEq_two_of_lift hg hab' F₀ F₁ (fun i => ?_) hinj hJ
  have h4 : ({0, (a' : ZMod m), (a' : ZMod m) + b', (b' : ZMod m)} : Finset (ZMod m)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  calc _ ≤ S₀.card * 4 := Nat.mul_le_mul
        (Finset.card_image_le.trans (Finset.card_filter_le _ _)) h4
    _ < m := hS₀

lemma exists_pairColouring_of_twistedPairCond {n a b : ℕ} [NeZero n] (hab : a ≠ b)
    (h : TwistedPairCond n a b) :
    ∃ S : Finset (ZMod n), S.card ≤ 8 ∧ Nonempty (PairColouring n (a, b) S) := by
  obtain ⟨d, L, w, rfl, hd, hdo, hL, hLo, hw0, hw, hwL, hcop, hb⟩ := h
  exact exists_pairColouring_twisted hd hdo hL hLo hw0 hw hwL hcop hab hb

/-- **Theorem 7 (`r = 2`).** A pair as in Theorem 5 (with `16 < m`) or a twisted-torus pair (with
`32 < m`), together with a disconnected pair `g (a', b')` of units mod `m`, `n = g m`, gives
ecd index 5.

**定理7（`r = 2`）。** `n = g m` とする。定理5の対（`16 < m`）またはねじれた円環の対
（`32 < m`）と、`m` を法として可逆な `a'`、`b'` による連結でない対 `g (a', b')` からなる
巡回グラフの ecd 指数は5である。 -/
theorem ecdIndexEq_of_pair_and_disconnected_units {g m : ℕ} [NeZero m] [NeZero (g * m)]
    (hg : 0 < g) {a b a' b' : ℕ} (hab' : a' ≠ b') (hm : 7 ≤ m) (hmo : m % 2 = 1)
    (ha' : Nat.Coprime a' m) (hb' : Nat.Coprime b' m)
    (ha1 : 0 < a') (ha2 : 2 * a' < m) (hb1 : 0 < b') (hb2 : 2 * b' < m)
    (hpair : ((((a.Coprime (g * m) ∧ b.Coprime (g * m)) ∨
      (3 * b = g * m ∧ a.Coprime b ∧ (a.Coprime 3 ∨ 39 ≤ g * m))) ∧ 16 < m) ∨
      (TwistedPairCond (g * m) a b ∧ 32 < m)))
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))
    (hJ : GoodJumps (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1 else (![(a, b), (g * a', g * b')] x.1).2))) :
    EcdIndexEq (C (g * m) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (g * a', g * b')] x.1).1
      else (![(a, b), (g * a', g * b')] x.1).2))) 5 := by
  classical
  have hA : 0 < a ∧ 2 * a < g * m :=
    ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have hB : 0 < b ∧ 2 * b < g * m :=
    ⟨hJ.pos _ (by simp), hJ.lt _ (by simp)⟩
  have hab : a ≠ b := fun h => by
    have := hinj (a₁ := (0, true)) (a₂ := (0, false)) (by simpa using h)
    simp at this
  have hgm : m ≤ g * m := Nat.le_mul_of_pos_left m hg
  refine ecdIndexEq_two_of_unit_lift hg hab' hm hmo ha' hb' ha1 ha2 hb1 hb2 ?_ hinj hJ
  rcases hpair with ⟨h, hm16⟩ | ⟨⟨d, L, w, hdL, hd, hdo, hL, hLo, hw0, hw, hwL, hcop, hb⟩, hm32⟩
  · have hnodd : (g * m) % 2 = 1 := Nat.odd_iff.mp hJ.odd
    obtain ⟨S, hS, hF⟩ := exists_pairColouring_unit_or_third (n := g * m) (a, b) hab hA hB hnodd
      (by lia) h
    exact ⟨S, by lia, hF⟩
  · obtain ⟨S, hS, hF⟩ := exists_pairColouring_of_twistedPairCond hab
      ⟨d, L, w, hdL, hd, hdo, hL, hLo, hw0, hw, hwL, hcop, hb⟩
    exact ⟨S, by lia, hF⟩

end EcdCirculants
