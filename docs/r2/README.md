# A proof for degree 8 (`r = 2`)

English · [日本語](README.ja.md)

This is the version of 23 December 2026.

This document proves the proposition below. The whole proof is verified in Lean (`EcdCirculants.ecdIndexEq_eight_regular`, standard three axioms). Note that the proof has not been peer reviewed by experts.

**Proposition.** Let `n ≥ 9` be odd and let `J` be a set of four jumps with `0 < j < n/2`. If `C_n(J)` is connected, its ecd index is 5.

## 1. Results used

Write `o(x) = n / gcd(n, x)` for the additive order.

- **(A)** The proposition holds for `n ≤ 63`. This is a finite check. Section 6 describes how it is done.
- **(B)** Every ecd of an 8-regular graph of odd order needs at least 5 colours.

A local `k`-class colouring gives each edge a class `0, …, k − 1` and a side (0 or 1) so that at every vertex the edges of each class are either none, or one of side 0 and one of side 1. Each class is then a union of even cycles along which the sides alternate. Hence a local `k`-class colouring gives a `k`-ecd.

By (B) it suffices to construct a local 5-class colouring for `n ≥ 65`.

## 2. Lemmas that make one class a square

**Lemma 1.** Let `k ≥ 7` be odd and let `C_k(p, q)` be connected and 4-regular. Then there is a local 3-class colouring in which the support of class 2 is exactly `{0, p, q, p + q}`. By translation the support can be made any `{v, v + p, v + q, v + p + q}`.

Proof.
If `p` and `q` are both coprime to `k`, this colouring was given in the proof of Theorem 4 of the README (`colourPair` in Lean).

Otherwise we may exchange `p` and `q` and assume `d = gcd(k, q) ≥ 3`. Put `L = k/d`. Both `d` and `L` are odd and at least 3. By connectedness `gcd(p, d) = 1`, and every element of `ℤ/k` can be written in exactly one way as `xp + yq` with `0 ≤ x < d` and `y ∈ ℤ/L`. There is an `s` with `0 ≤ s < L` and `dp = sq`. Replacing `p` by `−p` changes `s > 0` into `L − s` and only translates the square. Since `L` is odd, we may assume that `s` is even.

Regard the element `xp + yq` as the point in column `x` and row `y`. The edges of `p` (horizontal edges) go from `(x, y)` to `(x + 1, y)`, and to `(0, y + s)` if `x = d − 1`. The edges of `q` (vertical edges) go from `(x, y)` to `(x, y + 1)`. The following table gives the colours of the edges that start at `(x, y)`. The colour `2i + b` stands for class `i` and side `b`.

- The horizontal edges in column `x = 0`, in column `x = 1` and in the columns with even `x ≥ 2` have the three colours under `h`, in this order. The columns with odd `x ≥ 3` have the same colour as `x = 1`.
- The vertical edges in column `x = 0`, in column `x = 1` and in the columns `x ≥ 2` have the three colours under `v`, in this order.

| Row | `h` | `v` |
|---|---|---|
| `s > 0`, `y = 0` | 5, 0, 3 | 4, 4, 1 |
| `s > 0`, `y = 1` | 5, 2, 0 | 0, 3, 3 |
| `2 ≤ y < s`, `y` even | 2, 0, 1 | 3, 1, 2 |
| `2 ≤ y < s`, `y` odd | 2, 0, 1 | 0, 3, 3 |
| `y = s > 0` | 2, 0, 1 | 1, 1, 2 |
| `y > s > 0`, `y` odd | 2, 3, 1 | 3, 0, 0 |
| `y > s > 0`, `y` even | 2, 3, 1 | 0, 1, 2 |
| `s = 0`, `y = 0` | 5, 1, 2 | 4, 4, 0 |
| `s = 0`, `y = 1` | 5, 2, 3 | 2, 3, 1 |
| `s = 0`, `y ≥ 2`, `y` even | 1, 2, 0 | 3, 0, 3 |
| `s = 0`, `y ≥ 2`, `y` odd | 1, 2, 0 | 2, 3, 1 |

The colours of the four edges at a point depend only on the kinds of the row and the column. There are finitely many combinations of neighbouring kinds, and the local condition holds for all of them. Class 2 (colours 4 and 5) occurs only at the four points in columns 0, 1 and rows 0, 1. ∎

(This lemma is the statement of truth-mines #25, which settled Conjecture S, including the fact that the support is a square. The proof is independent of #25.)

**Lemma 2.** Let `d ≥ 7` be odd and let `p, q, s, t` be nonzero elements of `ℤ/d`. Suppose that `p ≠ ±q` and `s ≠ ±t`, and that the subgroups `⟨p, q⟩` and `⟨s, t⟩` both have order at least 7. We say that "the squares of `{p, q}` and `{s, t}` can be placed" if the following squares can be chosen so that no two of them meet:

- one square `{v, v + p, v + q, v + p + q}` in each coset of `⟨p, q⟩`;
- one square `{w, w + s, w + t, w + s + t}` in each coset of `⟨s, t⟩`.

If `d` divides `n` and the residues modulo `d` of the four jumps of `J` form pairs `{p, q}` and `{s, t}` whose squares can be placed, then `C_n(J)` has a local 5-class colouring.

Proof.
On `ℤ/d`, the edges of the jumps `p, q` split into connected 4-regular circulants, one on each coset of `⟨p, q⟩`. On each coset put the colouring of Lemma 1 with the support of class 2 at the chosen square. Do the same for the edges of `s, t`. Rename the classes 0, 1, 2 of the former to 0, 1, 4 and the classes 0, 1, 2 of the latter to 2, 3, 4. Since the squares do not meet, the condition for class 4 also holds at every vertex. Now give the edge `{x, x + j}` of `C_n(J)` the class and side of the edge of the jump `j mod d` that starts at `x mod d`. The eight classes and sides seen at `x` are those seen at `x mod d`, so the local condition holds. ∎

## 3. When counting places the squares

**Lemma 3.** Let `n` be odd. Suppose that `J` splits into two pairs `{p, q}` and `{s, t}` such that `⟨p, q⟩` and `⟨s, t⟩` both have order greater than 16. Then the squares of `{p, q}` and `{s, t}` can be placed over `ℤ/n`. Hence `C_n(J)` has a local 5-class colouring.

Proof.
Write `⟨p, q⟩ = gℤ/n` and `⟨s, t⟩ = hℤ/n` with divisors `g`, `h` of `n`. Exchanging the pairs, we may assume `g ≤ h`. The cosets of `⟨p, q⟩` are represented by `0, 1, …, g − 1`. For `v = 0, …, g − 1` choose the square `{v, v + p, v + q, v + p + q}`. These lie in different cosets, so they do not meet.

The set `S` of all points of the chosen squares is a union of four translates of a set of `g` consecutive numbers. Since `g ≤ h` and `h` divides `n`, `g` consecutive numbers are distinct modulo `h`. Hence each coset of `⟨s, t⟩` contains at most 4 points of `S`.

Take a coset of `⟨s, t⟩`. For a square `{w, w + s, w + t, w + s + t}` in it there are `n/h > 16` choices of `w`. At most 4 of them contain a given point of `S`, so at most 16 choices of `w` give a square that meets `S`. Hence we can choose a square that does not meet `S`. ∎

## 4. The remaining cases

**Lemma 4.** Let `n ≥ 65` be odd and let `C_n(J)` be connected. Suppose that in every split of `J` into two pairs, one of the pairs generates a subgroup of order at most 16. Then some three jumps of `J` generate a subgroup of order `m ∈ {7, 9, 11, 13, 15}`.

Proof.
The order of the subgroup generated by two jumps `x, y` is the least common multiple of `o(x)` and `o(y)`. Since `n` is odd, it is at most 15 if it is at most 16. There are three ways to split `J` into two pairs. From each choose a pair that generates a subgroup of order at most 15. Any two of the three chosen pairs share a jump, because two disjoint pairs belong to the same split. Hence one of the following holds.

- The three pairs share one jump `x`. If `o_1, o_2, o_3` are the orders of the other jumps, then `lcm(o(x), o_i) ≤ 15`. Since `C_n(J)` is connected, `n` is the least common multiple of these three numbers. If `o(x) = 3`, each of the three numbers is 3, 9 or 15, and `n ≤ 45`. If `o(x) = 5`, each is 5 or 15, and `n ≤ 15`. If `o(x) ≥ 7`, the only odd multiple of `o(x)` that is at most 15 is `o(x)` itself, and `n ≤ 15`. All of this contradicts `n ≥ 65`.
- The three pairs are all the pairs formed from three jumps `x, y, z`. Let `m` be the order of the subgroup generated by `x, y, z`.
  - If one of the orders is at least 7 and is not 9, the other two orders divide it, and `m ≤ 15`.
  - Otherwise every order is 3, 5 or 9. Since 9 and 5 do not occur together, `m` divides 9 or 15.

  A cyclic group of order `m` contains three nonzero elements that are distinct up to sign, so `m ≥ 7`. ∎

Let `h_1, h_2, h_3` be the three jumps of Lemma 4, let `a` be the remaining one, and write `n = mq`. Since `n ≥ 65`, we have `q ≥ 5`. The subgroup generated by the three jumps is `qℤ/n`, and we can write `h_i = q x_i`. The set `X = {x_1, x_2, x_3}` generates `ℤ/m`. Since `C_n(J)` is connected, `gcd(a, q) = 1`.

Multiplying `J` by a number coprime to `n` gives an isomorphic graph. A number coprime to `m` can be replaced by one that is equal to it modulo `m` and coprime to `n`. Hence `X` matters only up to multiplication by units of `ℤ/m` and signs. For the five values of `m` together there are 20 such `X`. The table below lists 19 of them. The remaining one is `m = 7`, `X = {1, 2, 3}`.

**Lemma 5.** Let `x_1, x_2, x_3` be the elements of `ℤ/m` in some row of the following table. Then for every odd `q ≥ 3` and every `a` with `gcd(a, q) = 1`, the graph `C_{mq}(a, qx_1, qx_2, qx_3)` has a local 5-class colouring.

| `m` | `x_1` | `x_2, x_3` | `(c, y)` | `w_0, w_1, w_2` |
|---|---|---|---|---|
| 9 | 1 | 2, 3 | (1, 8) | 0, 2, 2 |
| 9 | 1 | 2, 4 | (1, 8) | 0, 1, 1 |
| 11 | 1 | 2, 3 | (1, 10) | 0, 1, 1 |
| 11 | 1 | 2, 4 | (1, 10) | 0, 2, 2 |
| 13 | 1 | 2, 3 | (1, 12) | 0, 1, 1 |
| 13 | 1 | 2, 4 | (1, 12) | 0, 4, 4 |
| 13 | 1 | 2, 5 | (1, 12) | 0, 3, 3 |
| 13 | 1 | 3, 4 | (1, 12) | 0, 1, 1 |
| 15 | 1 | 2, 3 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 2, 4 | (1, 14) | 0, 7, 7 |
| 15 | 1 | 2, 5 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 2, 6 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 3, 4 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 3, 5 | (1, 14) | 0, 1, 1 |
| 15 | 3 | 1, 6 | (0, 9) (0, 10) (0, 2) | 0, 0, 1 |
| 15 | 1 | 4, 5 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 4, 6 | (1, 14) | 0, 1, 1 |
| 15 | 1 | 5, 6 | (1, 14) | 0, 1, 1 |
| 15 | 3 | 5, 6 | (0, 9) (0, 4) (0, 14) | 0, 0, 1 |

Proof.
Let `n = mq`. Since `gcd(a, q) = 1`, every element of `ℤ/n` can be written in exactly one way as `ca + qy` with `0 ≤ c < q` and `y ∈ ℤ/m`. We regard it as the point in column `c` and row `y`.

Put `e = gcd(m, x_1)`. The table has `e` points `(c, y)`, and their `y` represent each residue class modulo `e` once. The table is chosen so that no two of the following sets in columns 0, 1, 2 meet:

- for each `(c, y)` of the table, `{(c, y), (c, y + x_1), (c + 1, y), (c + 1, y + x_1)}`;
- in column `c = 0, 1, 2`, `{w_c, w_c + x_2, w_c + x_3, w_c + x_2 + x_3}`.

In every row of the table `x_2` and `x_3` generate `ℤ/m`. Hence the cosets of `⟨qx_2, qx_3⟩` are the columns themselves. In columns 0, 1, 2 choose the square of `w_c`, and in the other columns choose any square.

Let `⟨a, qx_1⟩ = e'ℤ/n`, so `e' = gcd(n, a, qx_1)`. Since `gcd(a, q) = 1`, the number `e'` is coprime to `q` and divides `a` and `e`. The coset of the point `ca + qy` is determined by `qy mod e'`. Since `e'` divides `e`, we can choose from the table one `(c, y)` in each coset of `⟨a, qx_1⟩`. Since `c + 1 ≤ 2 ≤ q − 1`, the corresponding set is `{v, v + a, v + qx_1, v + a + qx_1}` for `v = ca + qy`.

Thus the squares of `{a, qx_1}` and `{qx_2, qx_3}` are placed over `ℤ/n`. Since `q` does not divide `a`, we have `a ≠ ±qx_1`; also `x_2 ≠ ±x_3`. The order of `⟨qx_2, qx_3⟩` is `m ≥ 9`. The group `⟨a, qx_1⟩` maps onto `ℤ/q`, and the kernel contains `qx_1`, an element of order at least 3, so its order is at least 9. Hence Lemma 2 applies. ∎

**The case `m = 7`, `X = {1, 2, 3}`.** Here no choice of squares as in Lemma 5 exists. For this case we give a table of a 5-class colouring for `q = 5` directly (`seven.json`, which also contains a table for `q = 3`). The edges of `a` from the last column to the first shift the row by a constant. In the table all these edges have the same class and the same side, so the local condition holds whatever the shift is. Moreover, columns 1 and 3 of the table for `q = 5` have the same states. Repeated insertion of copies of columns 1 and 2 gives a colouring for every odd `q ≥ 5`.

Together, (A), Lemmas 3, 4 and 5 and the table for `m = 7` give the proposition. ∎

## 5. Checks of the tables

The tables and checking scripts are in [`computations/squares/`](../../computations/squares/). `check.py` finishes in a few seconds and verifies the following. It was run on 23 December 2026, and all checks passed.

- The 20 sets `X` exhaust all cases for the five values of `m`, up to units and signs.
- The table of Lemma 5 is correct. Moreover, it gives squares as in Lemma 2 in the 11,822 graphs with `q = 5, 7, …, 15` and all `a`.
- The table for `m = 7` is correct. The local condition was checked directly on the 658 graphs with `q = 3, 5, …, 21` and all `a`.
- The table of Lemma 1 is correct. The local condition and the position of class 2 were checked for `d ≤ 9`, `L ≤ 23` and all even `s`.
- The case analysis of Lemma 4 is correct for all quadruples of orders with `65 ≤ n ≤ 1501`.
- The choice in Lemma 3 is correct in 4,800 examples.

`endtoend.py` builds the 5-class colouring as in the proof above for randomly chosen sets with `65 ≤ n ≤ 99`. For 38 of 40 sets it checked the local condition at every vertex of `C_n(J)`. The other 2 sets belong to the table for `m = 7`, which `check.py` verifies.

## 6. Verification in Lean

The text corresponds to the Lean theorems as follows.

| Text | Lean theorem | File |
|---|---|---|
| Lemma 1 | `exists_squareColouring` | `SingleSquare.lean`, `SquarePair.lean` |
| Lemma 2 | `ecdIndexEq_two_of_placement` | `Quotient.lean`, `Placement.lean` |
| Lemma 3 | `ecdIndexEq_of_large_pairs` | `Counting.lean`, `EightRegular.lean` |
| Lemma 4 | `no_star`, `triangle_case` | `EightRegular.lean` |
| Tables for the remaining cases | `ecdIndexEq_of_columnTable` | `Columns.lean`, `Instances/ColumnTables.lean` |
| (A) | `ecdIndexEq_of_smallOrders` | `Instances/SmallCheck.lean`, `Instances/SmallEight.lean` |
| Whole proof | `ecdIndexEq_eight_regular` | `Instances/SmallEight.lean` |

For the remaining cases the Lean proof does not use Lemma 5. For the five values of `m` it gives each of the 70 triples `x_1 < x_2 < x_3 < m/2` that generate `ℤ/m` a table of 5 classes of the same form as in the case `m = 7`, and checks them with `decide +kernel`.

For `n ≤ 63`, the sets to which Lemma 3 or the 70 tables apply are settled in the same way. By the case analysis of Lemma 4, `n` is one of 9, 11, 13, 15, 21, 27, 33, 39, 45 for the remaining sets (`ecdIndexEq_eight_regular_or`). For these nine values of `n` the kernel runs through all sets of four jumps (`allCovered`). There are 994 remaining sets, and multiplication by units reduces them to 104 representatives. For the representatives we use the certificates of v0.5.0.
