import EcdCirculants.PairsColouring

/-!
# Four jumps and `n = 33, 39, 45, 75`: two pairs placed by first fit

The kernel checks that the 4-cycles of two pairs can be placed on fewer than `n / 2` vertices.
-/

namespace EcdCirculants

/-! ### The finite checks -/

/-- Some arrangement of the four jumps passes `pack2OK`. -/
def quad2OK (n a b c d : ℕ) : Bool :=
  pack2OK n a b c d || (pack2OK n a c b d || (pack2OK n a d b c ||
    (pack2OK n c d a b || (pack2OK n b d a c || pack2OK n b c a d))))

lemma avoidsTwo_of_quad2 {n a b c d : ℕ} (hJ : GoodJumps n {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h : quad2OK n a b c d = true) :
    AvoidsTwo n {a, b, c, d} := by
  have e1 : ({a, b, c, d} : Finset ℕ) = {a, b} ∪ {c, d} := by ext; simp <;> tauto
  have e2 : ({a, b, c, d} : Finset ℕ) = {a, c} ∪ {b, d} := by ext; simp <;> tauto
  have e3 : ({a, b, c, d} : Finset ℕ) = {a, d} ∪ {b, c} := by ext; simp <;> tauto
  have e4 : ({a, b, c, d} : Finset ℕ) = {c, d} ∪ {a, b} := by ext; simp <;> tauto
  have e5 : ({a, b, c, d} : Finset ℕ) = {b, d} ∪ {a, c} := by ext; simp <;> tauto
  have e6 : ({a, b, c, d} : Finset ℕ) = {b, c} ∪ {a, d} := by ext; simp <;> tauto
  simp only [quad2OK, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · rw [e1] at hJ ⊢; exact avoidsTwo_of_pack2 hJ hab hcd (by simp; tauto) h
  · rw [e2] at hJ ⊢; exact avoidsTwo_of_pack2 hJ hac hbd (by simp; tauto) h
  · rw [e3] at hJ ⊢; exact avoidsTwo_of_pack2 hJ had hbc (by simp; tauto) h
  · rw [e4] at hJ ⊢; exact avoidsTwo_of_pack2 hJ hcd hab (by simp; tauto) h
  · rw [e5] at hJ ⊢; exact avoidsTwo_of_pack2 hJ hbd hac (by simp; tauto) h
  · rw [e6] at hJ ⊢; exact avoidsTwo_of_pack2 hJ hbc had (by simp; tauto) h

/-- Three of the four numbers are divisible by `e`. -/
def threeDiv (e a b c d : ℕ) : Bool :=
  (a % e == 0 && b % e == 0 && c % e == 0) || (a % e == 0 && b % e == 0 && d % e == 0) ||
    (a % e == 0 && c % e == 0 && d % e == 0) || (b % e == 0 && c % e == 0 && d % e == 0)

/-- All sets `a < b < c < d` of connected jumps below `k`, except those with three multiples of
`e`. -/
def allQuads (n e k : ℕ) : Bool :=
  (List.range k).all fun d => (List.range d).all fun c => (List.range c).all fun b =>
    (List.range b).all fun a => a == 0 || (threeDiv e a b c d ||
      (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd n a) b) c) d != 1 || quad2OK n a b c d))

lemma allQuads_33 : allQuads 33 33 17 = true := by decide +kernel
lemma allQuads_39 : allQuads 39 39 20 = true := by decide +kernel
lemma allQuads_45 : allQuads 45 5 23 = true := by decide +kernel

/-- Three jumps in the subgroup of order 15 for `n = 75`. -/
def quads75 : Bool :=
  (List.range 8).all fun z => (List.range z).all fun y => (List.range y).all fun x => x == 0 ||
    (List.range 38).all fun a => a % 5 == 0 ||
      (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd 75 (5 * x)) (5 * y)) (5 * z)) a != 1 ||
        quad2OK 75 (5 * x) (5 * y) (5 * z) a)

lemma quads75_ok : quads75 = true := by decide +kernel

end EcdCirculants
