import EcdCirculants.BlockMain

/-! # Six jumps in three pairs of order greater than 32, used in `LargeTwelve.lean` -/

namespace EcdCirculants

lemma pairs_disjoint {a b c d : ℕ} (h1 : ¬ a = c) (h2 : ¬ a = d) (h3 : ¬ b = c) (h4 : ¬ b = d) :
    Disjoint ({a, b} : Finset ℕ) {c, d} := by
  rw [Finset.disjoint_left]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  intro y h h'
  rcases h with h | h <;> rcases h' with h' | h'
  exacts [h1 (h.symm.trans h'), h2 (h.symm.trans h'), h3 (h.symm.trans h'), h4 (h.symm.trans h')]

/-- Three disjoint pairs of order greater than 32. -/
lemma pm_case {n x₁ x₂ x₃ x₄ x₅ x₆ : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hnd : [x₁, x₂, x₃, x₄, x₅, x₆].Nodup) (hJe : J = [x₁, x₂, x₃, x₄, x₅, x₆].toFinset)
    (h1 : 32 < Nat.lcm (n / Nat.gcd n x₁) (n / Nat.gcd n x₂))
    (h2 : 32 < Nat.lcm (n / Nat.gcd n x₃) (n / Nat.gcd n x₄))
    (h3 : 32 < Nat.lcm (n / Nat.gcd n x₅) (n / Nat.gcd n x₆)) : EcdIndexEq (C n J) 7 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    have := hJ.odd; rw [h] at this; exact absurd this (by decide)
  have hU : (Finset.univ.biUnion fun i : Fin 3 =>
      ({![x₁, x₃, x₅] i, ![x₂, x₄, x₆] i} : Finset ℕ)) = J := by
    rw [hJe]; ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons]
    simp [or_assoc]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := hnd
  have := ecdIndexEq_of_pair_orders (n := n) (r := 3) (by norm_num) ![x₁, x₃, x₅] ![x₂, x₄, x₆]
    (by intro i; fin_cases i <;> simp [*])
    (by
      intro i i' h
      fin_cases i <;> fin_cases i'
      · exact absurd rfl h
      · exact pairs_disjoint a2 a3 b1 b2
      · exact pairs_disjoint a4 a5 b3 b4
      · exact (pairs_disjoint a2 a3 b1 b2).symm
      · exact absurd rfl h
      · exact pairs_disjoint c2 c3 d1 d2
      · exact (pairs_disjoint a4 a5 b3 b4).symm
      · exact (pairs_disjoint c2 c3 d1 d2).symm
      · exact absurd rfl h)
    (by rw [hU]; exact hJ) 0
    (by intro i; rw [pair_order hn]; fin_cases i <;> assumption)
    (by intro i _; rw [pair_order hn]; fin_cases i <;> assumption)
  rwa [hU] at this

end EcdCirculants
