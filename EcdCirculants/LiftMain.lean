import EcdCirculants.Lift
import EcdCirculants.Merge
import Mathlib.Data.Fin.VecNotation

/-!
# Two pairs, one of them disconnected

Let `n = g m`.  Suppose the pair `(a, b)` has a pair colouring with class `2` in `S₀`, and
`C_m(a', b')` has one with class `2` in `S₁`.  If every copy `i` (vertices `≡ i mod g`) meets
`S₀` in fewer than `m / |S₁|` positions, then the copies of the second colouring can be
translated so that the two classes `2` are disjoint (`exists_lift_avoid`), and
`C_n(a, b, g a', g b')` has ecd index `5`.
-/

namespace EcdCirculants

/-- **One pair and one disconnected pair.** -/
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

end EcdCirculants
