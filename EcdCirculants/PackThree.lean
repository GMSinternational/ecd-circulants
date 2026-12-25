import EcdCirculants.Pack

/-!
# Placing the 4-cycles of three pairs by first fit

`pack3OK` places the 4-cycles of all three pairs directly, one after another, such that no vertex
is used twice.  It is used for the few sets of six jumps where `packOK` fails.  All vertices count
for one residue class with room for 255, which is no restriction for the orders in question.
-/

namespace EcdCirculants

/-- The 4-cycles of the pairs `a, b` and `c, d` and `e, f` can be placed by first fit. -/
def pack3OK (n a b c d e f : ℕ) : Bool :=
  ev a fun a => ev b fun b => ev c fun c => ev d fun d => ev e fun e => ev f fun f =>
  ev (Nat.gcd (Nat.gcd n a) b) fun h => ev (Nat.gcd (Nat.gcd n c) d) fun h' =>
    ev (Nat.gcd (Nat.gcd n e) f) fun h'' =>
      match placeAll n 1 255 h a b (n / h) h 0 0 with
      | none => false
      | some st =>
        match placeAll n 1 255 h' c d (n / h') h' st.1 st.2 with
        | none => false
        | some st => (placeAll n 1 255 h'' e f (n / h'') h'' st.1 st.2).isSome

/-- **Three pairs, placed directly.** Let the six jumps of `C_n(J)` split into three pairs, each of
which generates a subgroup of order at least 7. If `pack3OK` places the 4-cycles of all three pairs,
the ecd index is 7.

**直接置いた3つの対。** `C_n(J)` の6つのジャンプが、位数が 7 以上の部分群を生成する3つの対に
分かれるとする。`pack3OK` が3つの対すべての 4 サイクルを置ければ、ecd 指数は 7 である。 -/
theorem ecdIndexEq_of_pack3 {n a b c d e f : ℕ} {J : Finset ℕ} (hJ : GoodJumps n J)
    (hJe : J = {e, f} ∪ ({a, b} ∪ {c, d})) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hd1 : Disjoint ({a, b} : Finset ℕ) {c, d})
    (hd2 : Disjoint ({e, f} : Finset ℕ) ({a, b} ∪ {c, d}))
    (h1 : 7 ≤ n / Nat.gcd (Nat.gcd n a) b) (h2 : 7 ≤ n / Nat.gcd (Nat.gcd n c) d)
    (h3 : 7 ≤ n / Nat.gcd (Nat.gcd n e) f) (h : pack3OK n a b c d e f = true) :
    EcdIndexEq (C n J) 7 := by
  classical
  have hno : n % 2 = 1 := Nat.odd_iff.mp hJ.odd
  have : NeZero n := ⟨by lia⟩
  have hp : ∀ x, x ∈ J → 0 < x ∧ 2 * x < n := fun x hx => ⟨hJ.pos x hx, hJ.lt x hx⟩
  have pa := hp a (by simp [hJe])
  have pb := hp b (by simp [hJe])
  have pc := hp c (by simp [hJe])
  have pd := hp d (by simp [hJe])
  have pe := hp e (by simp [hJe])
  have pf := hp f (by simp [hJe])
  unfold pack3OK at h
  simp only [ev_eq] at h
  split at h
  · exact absurd h (by simp)
  next st₁ hst₁ =>
  split at h
  · exact absurd h (by simp)
  next st₂ hst₂ =>
  obtain ⟨st₃, hst₃⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t₁, Q₁, hQ₁, -, hA₁⟩ := placeAll_spec (by norm_num) (accounts_zero 1 255) hst₁
  obtain ⟨t₂, Q₂, hQ₂, hd₂, hA₂⟩ := placeAll_spec (by norm_num) hA₁ hst₂
  obtain ⟨t₃, Q₃, hQ₃, hd₃, -⟩ := placeAll_spec (by norm_num) hA₂ hst₃
  rw [Finset.union_empty] at hd₂ hd₃
  obtain ⟨F⟩ := exists_placed_pair hno hab pa.1 pa.2 pb.1 pb.2 h1 t₁ hQ₁
  obtain ⟨G⟩ := exists_placed_pair hno hcd pc.1 pc.2 pd.1 pd.2 h2 t₂ hQ₂
  obtain ⟨H⟩ := exists_placed_pair hno hef pe.1 pe.2 pf.1 pf.2 h3 t₃ hQ₃
  have key : ∀ {A B : Finset ℕ}, Disjoint A B →
      Disjoint (Finset.univ.filter fun w : ZMod n => w.val ∈ A)
        (Finset.univ.filter fun w : ZMod n => w.val ∈ B) := fun hAB =>
    Finset.disjoint_filter.mpr fun w _ hw hw' => Finset.disjoint_left.mp hAB hw hw'
  have := ecdIndexEq_of_two_blocks H (F.union G hd1 (key hd₂.symm)) (Finset.card_pair hef)
    (by rw [Finset.card_union_of_disjoint hd1, Finset.card_pair hab, Finset.card_pair hcd]) hd2
    (Finset.disjoint_union_right.mpr
      ⟨key (hd₃.mono_right Finset.subset_union_right),
        key (hd₃.mono_right Finset.subset_union_left)⟩)
    (by rw [← hJe]; exact hJ) (by rw [← hJe]; exact ⟨a, by simp [hJe]⟩)
  rwa [← hJe] at this

attribute [irreducible] pack3OK

end EcdCirculants
