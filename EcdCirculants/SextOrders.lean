import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Orders of six jumps

A finite statement about the orders of six jumps, checked by the kernel in `Instances/Sext*.lean`.
Orders up to 31 are odd numbers from 3 to 31, and `33` stands for any larger order.  For six
orders in nondecreasing order, at most one of them equal to 3, one of the following holds:
three disjoint pairs have least common multiples greater than 32 (`pm6`); four of the orders have
pairwise least common multiples at most 32 (`quad6`); no order is large and the least common multiple
of all six is at most 465 or equal to 945.
-/

namespace EcdCirculants

/-- The possible orders; `33` stands for every order greater than 32. -/
def ordVals : List ℕ := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33]

/-- The pair generates a subgroup of order greater than 32. -/
def lg (a b : ℕ) : Bool := a == 33 || b == 33 || Nat.blt 32 (Nat.lcm a b)

/-- Two disjoint large pairs. -/
def pm4 (a b c d : ℕ) : Bool := lg a b && lg c d || lg a c && lg b d || lg a d && lg b c

/-- Three disjoint large pairs. -/
def pm6 (a b c d e f : ℕ) : Bool :=
  lg a b && pm4 c d e f || lg a c && pm4 b d e f || lg a d && pm4 b c e f ||
    lg a e && pm4 b c d f || lg a f && pm4 b c d e

/-- No large pair among four. -/
def sm4 (a b c d : ℕ) : Bool :=
  !lg a b && !lg a c && !lg a d && !lg b c && !lg b d && !lg c d

/-- Four of the six without a large pair. -/
def quad6 (a b c d e f : ℕ) : Bool :=
  sm4 a b c d ||
    sm4 a b c e ||
    sm4 a b c f ||
    sm4 a b d e ||
    sm4 a b d f ||
    sm4 a b e f ||
    sm4 a c d e ||
    sm4 a c d f ||
    sm4 a c e f ||
    sm4 a d e f ||
    sm4 b c d e ||
    sm4 b c d f ||
    sm4 b c e f ||
    sm4 b d e f ||
    sm4 c d e f

/-- The least common multiple of all six is at most 465 or equal to 945. -/
def low6 (a b c d e f : ℕ) : Bool :=
  Nat.blt f 33 && (Nat.ble (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm a b) c) d) e) f) 465 ||
    Nat.beq (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm a b) c) d) e) f) 945)

/-- The statement for a given smallest order `a`. -/
def sextCheck (a : ℕ) : Bool :=
  ordVals.all fun b => Nat.blt b a || (a == 3 && b == 3) || ordVals.all fun c => Nat.blt c b ||
    ordVals.all fun d => Nat.blt d c || ordVals.all fun e => Nat.blt e d ||
      ordVals.all fun f => Nat.blt f e ||
        (pm6 a b c d e f || quad6 a b c d e f || low6 a b c d e f)

/-- Four orders at most 31 with pairwise least common multiples at most 32. -/
lemma sm4_lcm : ∀ a ∈ ordVals, ∀ b ∈ ordVals, lg a b = false → ∀ c ∈ ordVals, lg a c = false →
    lg b c = false → ∀ d ∈ ordVals, lg a d = false → lg b d = false → lg c d = false →
      Nat.lcm (Nat.lcm (Nat.lcm a b) c) d ≤ 31 := by
  decide +kernel

end EcdCirculants
