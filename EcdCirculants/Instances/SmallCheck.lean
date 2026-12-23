import EcdCirculants.EightRegular
import EcdCirculants.Instances.SmallCerts
import EcdCirculants.Iso

/-!
# The search through all sets of four jumps for the nine small orders

For `n = 9, 11, 13, 15, 21, 27, 33, 39, 45` the kernel runs through all sets of four jumps
(`allCovered`): a set splits into two pairs with large subgroups, or contains three jumps in a small
subgroup of index at least 5, or is a unit multiple of one of 104 sets with a certificate.
-/

namespace EcdCirculants

open Cert

/-- All certificates. -/
def smallCerts : List (ℕ × List ℕ × List ℕ) :=
  smallCerts1 ++ smallCerts2 ++ smallCerts3 ++ smallCerts4

lemma smallCerts1_ok : (smallCerts1.all fun e => certOK e.1 e.2.1 e.2.2) = true := by decide +kernel
lemma smallCerts2_ok : (smallCerts2.all fun e => certOK e.1 e.2.1 e.2.2) = true := by decide +kernel
lemma smallCerts3_ok : (smallCerts3.all fun e => certOK e.1 e.2.1 e.2.2) = true := by decide +kernel
lemma smallCerts4_ok : (smallCerts4.all fun e => certOK e.1 e.2.1 e.2.2) = true := by decide +kernel

/-! ### Multiplication by a unit -/

/-- The representative of `±x` modulo `n` in `[0, n / 2]`. -/
def nm (n x : ℕ) : ℕ := min (x % n) (n - x % n)

lemma nm_cast {n : ℕ} (hn : 0 < n) (x : ℕ) :
    ((nm n x : ℕ) : ZMod n) = x ∨ ((nm n x : ℕ) : ZMod n) = -(x : ZMod n) := by
  unfold nm
  rcases min_choice (x % n) (n - x % n) with h | h <;> rw [h]
  · exact Or.inl (ZMod.natCast_mod x n)
  · right
    rw [Nat.cast_sub (Nat.mod_lt x hn).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

/-- `u J = ± R` as sets, `u` coprime to `n`. -/
def unitB (n u : ℕ) (J R : List ℕ) : Bool :=
  Nat.gcd u n == 1 && (R.all fun r => J.any fun j => nm n (u * j) == r) &&
    J.all fun j => R.contains (nm n (u * j))

lemma ecdIndexEq_of_unitB {n u k : ℕ} (hn : 0 < n) {J R : List ℕ} (h : unitB n u J R = true)
    (hR : EcdIndexEq (C n R.toFinset) k) : EcdIndexEq (C n J.toFinset) k := by
  simp only [unitB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨hu, h1⟩, h2⟩ := h
  let U : (ZMod n)ˣ := ZMod.unitOfCoprime u hu
  have hU : (U : ZMod n) = u := ZMod.coe_unitOfCoprime u hu
  have hinj : ∀ x y : ZMod n, (u : ZMod n) * x = u * y → x = y := fun x y h => by
    rw [← hU] at h
    simpa [← mul_assoc] using congrArg (((U⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) h
  have hmem : ∀ (L : List ℕ) (z : ZMod n), z ∈ jumps n L.toFinset ↔ ∃ j ∈ L, (j : ZMod n) = z := by
    intro L z; simp [jumps]
  refine ecdIndexEq_of_iso (circulantIsoMul U⁻¹ R.toFinset J.toFinset fun z => ?_) hR
  rw [inv_inv, hU]
  simp only [hmem]
  constructor
  · intro h
    obtain ⟨j, hj, hz⟩ : ∃ j ∈ J, (j : ZMod n) = z ∨ (j : ZMod n) = -z := by
      rcases h with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      exacts [⟨j, hj, Or.inl h⟩, ⟨j, hj, Or.inr h⟩]
    have hr := h2 j hj
    have hc := nm_cast hn (u * j)
    rw [Nat.cast_mul] at hc
    rcases hz with hz | hz <;> rcases hc with hc | hc <;> rw [hz] at hc
    · exact Or.inl ⟨_, hr, hc⟩
    · exact Or.inr ⟨_, hr, hc⟩
    · exact Or.inr ⟨_, hr, by rw [hc]; ring⟩
    · exact Or.inl ⟨_, hr, by rw [hc]; ring⟩
  · intro h
    obtain ⟨r, hr, hz⟩ : ∃ r ∈ R, (r : ZMod n) = u * z ∨ (r : ZMod n) = -(u * z) := by
      rcases h with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      exacts [⟨j, hj, Or.inl h⟩, ⟨j, hj, Or.inr h⟩]
    obtain ⟨j, hj, rfl⟩ := h1 r hr
    have hc := nm_cast hn (u * j)
    rw [Nat.cast_mul] at hc
    rcases hz with hz | hz <;> rcases hc with hc | hc <;> rw [hc] at hz
    · exact Or.inl ⟨j, hj, hinj _ _ hz⟩
    · exact Or.inr ⟨j, hj, hinj _ _ (by linear_combination -hz)⟩
    · exact Or.inr ⟨j, hj, hinj _ _ (by linear_combination hz)⟩
    · exact Or.inl ⟨j, hj, hinj _ _ (by linear_combination -hz)⟩

/-- Product of the `gcd (n, j)`, an invariant under units. -/
def gcdKey (n : ℕ) (J : List ℕ) : ℕ := J.foldl (fun t j => t * Nat.gcd n j) 1

/-- Some certificate belongs to a unit multiple of `J`. -/
def certB (n : ℕ) (J : List ℕ) : Bool :=
  smallCerts.any fun x => x.1 == n && (gcdKey n x.2.1 == gcdKey n J &&
    (x.2.1.length == 4 && (List.range n).any fun u => unitB n u J x.2.1))

/-! ### The search through all sets -/

/-- Both pairs generate subgroups of order greater than 16. -/
def largeB (n a b p q : ℕ) : Bool :=
  decide (16 < n / Nat.gcd (Nat.gcd n a) b) && decide (16 < n / Nat.gcd (Nat.gcd n p) q)

/-- Three jumps generate a subgroup of order 7, 9, 11, 13 or 15 and index at least 5. -/
def tripleB (n x y z : ℕ) : Bool :=
  decide (5 ≤ Nat.gcd (Nat.gcd (Nat.gcd n x) y) z) &&
    [7, 9, 11, 13, 15].contains (n / Nat.gcd (Nat.gcd (Nat.gcd n x) y) z)

/-- One of the three arguments applies to the jumps `a < b < c < e`. -/
def coveredB (n a b c e : ℕ) : Bool :=
  Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) e != 1 ||
  largeB n a b c e || largeB n a c b e || largeB n a e b c ||
  tripleB n a b c || tripleB n a b e || tripleB n a c e || tripleB n b c e ||
  certB n [a, b, c, e]

/-- `coveredB` for all `a < b < c < e < n / 2`. -/
def allCoveredB (n : ℕ) : Bool :=
  (List.range (n / 2 + 1)).all fun e => (List.range e).all fun c => (List.range c).all fun b =>
    (List.range b).all fun a => a == 0 || coveredB n a b c e

lemma allCovered_27 : ([9, 11, 13, 15, 21, 27].all allCoveredB) = true := by decide +kernel
lemma allCovered_33 : allCoveredB 33 = true := by decide +kernel
lemma allCovered_39 : allCoveredB 39 = true := by decide +kernel
lemma allCovered_45 : allCoveredB 45 = true := by decide +kernel

lemma allCovered {n : ℕ} (hn : n ∈ smallOrders) : allCoveredB n = true := by
  have h27 := List.all_eq_true.mp allCovered_27
  simp only [smallOrders, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h27 _ (by simp), h27 _ (by simp), h27 _ (by simp), h27 _ (by simp), h27 _ (by simp),
    h27 _ (by simp), allCovered_33, allCovered_39, allCovered_45]

lemma ecdIndexEq_of_mem_smallCerts {n : ℕ} {L rows : List ℕ} (h : (n, L, rows) ∈ smallCerts) :
    EcdIndexEq (C n L.toFinset) (L.length + 1) := by
  refine ecdIndexEq_of_certOK n L rows ?_
  simp only [smallCerts, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact List.all_eq_true.mp smallCerts1_ok _ h
  · exact List.all_eq_true.mp smallCerts2_ok _ h
  · exact List.all_eq_true.mp smallCerts3_ok _ h
  · exact List.all_eq_true.mp smallCerts4_ok _ h

end EcdCirculants
