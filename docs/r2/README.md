# A computer-assisted proof for degree 8 (`r = 2`)

English · [日本語](README.ja.md)

This is the version of 23 December 2026.

This document proves the proposition below. The proof consists of a written argument, Lean theorems of truth-mines, and checks of finitely many tables.
The verification of the whole proof in Lean is still to come. Note that it has not been peer reviewed by experts.

**Proposition.** Let `n ≥ 9` be odd and let `J` be a set of four jumps with `0 < j < n/2`. If `C_n(J)` is connected, its ecd index is 5.

## 1. Results used

Write `o(x) = n / gcd(n, x)` for the additive order.

- **(A)** The proposition holds for `n ≤ 63`. Lean theorems of this repository (v0.5.0) treat representatives of the isomorphism classes, and a Python check shows that the representatives exhaust all sets.
- **(B)** A connected 4-regular circulant `C_k(p, q)` (`k ≥ 7` odd) has a local 3-class colouring in which one class has support of exactly 4 vertices (tomato414941/truth-mines #25, Lean).
- **(C)** If `J` splits into two pairs that generate connected factors and `n > 16`, the ecd index is 5 (#25, Lean).
- **(D)** If all jumps have order greater than 16, or at least two jumps have order greater than 32, the ecd index is 5 (truth-mines #235, Lean).
- **(E)** Every ecd of an 8-regular graph of odd order needs at least 5 colours.

A local `k`-class colouring gives each edge a class `0, …, k − 1` and a side (0 or 1) so that at every vertex the edges of each class are either none, or one of side 0 and one of side 1. Each class is then a union of even cycles along which the sides alternate. Hence a local `k`-class colouring gives a `k`-ecd.

By (E) it suffices to construct a local 5-class colouring for `n ≥ 65`.

## 2. Lemmas that make one class a square

**Lemma 1.** Let `k ≥ 7` be odd and let `C_k(p, q)` be connected and 4-regular. Then there is a local 3-class colouring in which the support of class 2 is exactly `{0, p, q, p + q}`. By translation the support can be made any `{v, v + p, v + q, v + p + q}`.

Proof.
Take the colouring of (B) and let class 2 be the class with support of 4 vertices. Class 2 is a union of even cycles on 4 vertices, so it is a single 4-cycle. A 4-cycle is a closed walk of four steps `±p`, `±q` with sum 0 in which no step cancels the previous one. Since `k` is odd, `p ≠ ±q` and `p, q ≠ 0`, the steps can only be of the following two kinds.

- The form `p, q, −p, −q` (up to signs and order). The four vertices then have the form `{v, v + p, v + q, v + p + q}`.
- The form `3p ± q = 0` or `p ± 3q = 0`.

If `q ≠ ±3p` and `p ≠ ±3q`, only the first kind occurs.

There remains the case `q = ±3p` (or the same with `p` and `q` exchanged). By connectedness `p` is invertible, and multiplication by `p⁻¹` leads to `C_k(1, 3)`. A difference in sign becomes a translation of the support. For `C_k(1, 3)`, colourings with support `{0, 1, 3, 4}` are given by tables for `k = 7, 9, 11, 13, 15, 17` (`c13.json`). In the tables for `k = 15, 17`, the states of three consecutive rows equal those of the three rows four rows later. The local condition of `C_k(1, 3)` depends only on four consecutive rows, so these four rows can be inserted any number of times. This gives a colouring for every odd `k ≥ 7`. ∎

**Lemma 2.** Let `d ≥ 7` be odd and let `p, q, s, t` be nonzero elements of `ℤ/d`. Suppose that `p ≠ ±q` and `s ≠ ±t`, and that the subgroups `⟨p, q⟩` and `⟨s, t⟩` both have order at least 7. We say that "the squares of `{p, q}` and `{s, t}` can be placed" if the following squares can be chosen so that no two of them meet:

- one square `{v, v + p, v + q, v + p + q}` in each coset of `⟨p, q⟩`;
- one square `{w, w + s, w + t, w + s + t}` in each coset of `⟨s, t⟩`.

If `d` divides `n` and the residues modulo `d` of the four jumps of `J` form pairs `{p, q}` and `{s, t}` whose squares can be placed, then `C_n(J)` has a local 5-class colouring.

Proof.
On `ℤ/d`, the edges of the jumps `p, q` split into connected 4-regular circulants, one on each coset of `⟨p, q⟩`. On each coset put the colouring of Lemma 1 with the support of class 2 at the chosen square. Do the same for the edges of `s, t`. Rename the classes 0, 1, 2 of the former to 0, 1, 4 and the classes 0, 1, 2 of the latter to 2, 3, 4. Since the squares do not meet, the condition for class 4 also holds at every vertex. Now give the edge `{x, x + j}` of `C_n(J)` the class and side of the edge of the jump `j mod d` that starts at `x mod d`. The eight classes and sides seen at `x` are those seen at `x mod d`, so the local condition holds. ∎

## 3. The form of the remaining cases

Let `n ≥ 65` and suppose that neither (C) nor (D) applies to `J`. Since (D) does not apply, the following two statements hold.

- Some jump has order at most 16.
- At most one jump has order greater than 32.

Hence we can choose three jumps `h_1, h_2, h_3`, all of order at most 32 and one of them of order at most 16. Let `a` be the remaining jump. Let `m` be the order of the subgroup generated by the three jumps, and write `n = mq`. The subgroup is `qℤ/n`, and we can write `h_i = q x_i`. The set `X = {x_1, x_2, x_3}` generates `ℤ/m`, and `m` is the least common multiple of the three orders. Since `C_n(J)` is connected, `gcd(a, q) = 1`. Multiplying `J` by a number coprime to `n` gives an isomorphic graph. Numbers coprime to `m` lift to numbers coprime to `n`, so `X` matters only up to multiplication by units of `ℤ/m` and signs.

There are 942 such `(m, X)` (`shapes_all.json`). The number `m` takes 322 values, and the largest is 13,485.

## 4. The case `q ≥ 3`

**Lemma 3.** Let `m'` be a divisor of `m` such that `x_1, x_2, x_3` are nonzero modulo `m'` and `x_2 ≠ ±x_3`. Suppose that `K = ⟨x_2, x_3⟩ ⊂ ℤ/m'` has order at least 7, and put `e = gcd(m', x_1)`. Suppose that the three columns `{0, 1, 2} × ℤ/m'` contain the following sets, no two of which meet:

- for each `i = 0, …, e − 1`, one set `{(c, y), (c, y + x_1), (c + 1, y), (c + 1, y + x_1)}` with `c ∈ {0, 1}` and `y ≡ i (mod e)`;
- in each column, for each coset of `K`, one set `{y, y + x_2, y + x_3, y + x_2 + x_3}` in that coset.

Then for every odd `q ≥ 3` and every `a` with `gcd(a, q) = 1`, the graph `C_{mq}(a, qx_1, qx_2, qx_3)` has a local 5-class colouring.

Proof.
Put `d = m'q`. Since `gcd(a, q) = 1`, every element of `ℤ/d` can be written in exactly one way as `ca + qy` with `0 ≤ c < q` and `y ∈ ℤ/m'`. We regard it as the point in column `c` and row `y`.

The cosets of the subgroup generated by `{qx_2, qx_3}` are the cosets of `K` inside the columns. In columns 0, 1, 2 choose the given squares, and in the other columns choose any squares.

The subgroup generated by `{a, qx_1}` is `e'ℤ/d` with `e' = gcd(m'q, a, qx_1)`. Since `gcd(a, q) = 1`, the number `e'` divides `a` and `e` and is coprime to `q`. The coset of the point `ca + qy` is determined by `qy mod e'`. Since `e'` divides `e`, for each of the `e'` cosets we can choose a corresponding set among the `e` given ones. Since `c + 1 ≤ 2 ≤ q − 1`, the chosen set is `{v, v + a, v + qx_1, v + a + qx_1}` for `v = ca + qy`.

Since `q` does not divide `a`, we have `a ≠ ±qx_1`. The group `⟨a, qx_1⟩` maps onto `ℤ/q`, and the kernel contains `qx_1`, an element of order at least 3, so its order is at least `3q ≥ 9`. All assumptions of Lemma 2 are now satisfied. ∎

For 941 of the 942 pairs `(m, X)`, all except `(7, {1, 2, 3})`, we made a table of the sets in Lemma 3 (`square_columns.jsonl`).

**The case `(7, {1, 2, 3})`.** The sets of Lemma 3 do not exist here. For this case we give tables of 5-class colourings for `q = 3` and `q = 5` directly (`seven.json`). In terms of columns and rows, the edges of `a` from the last column to the first shift the row by a constant. In the tables all these edges have the same class and the same side, so the local condition holds whatever the shift is. Moreover, columns 1 and 3 of the table for `q = 5` have the same states. Repeated insertion of copies of columns 1 and 2 gives a colouring for every odd `q ≥ 5`.

## 5. The case `q = 1`

Here `n = m` is one of the 322 values and `J` has the form `X ∪ {a}`. If another choice of the three jumps gives `q ≥ 3`, Section 4 applies. After removing the sets covered by (C) or (D) and the sets settled by another choice, 502,350 triples `(n, X, a)` with `n ≥ 65` remain. For all of them we made a table of a number `d` and a placement of squares that satisfy the assumptions of Lemma 2 (`special_cases.txt.gz`, `special_squares.jsonl.gz`). There are 199,267 placements.

Together, (A), Section 4 and Section 5 give the proposition. ∎

## 6. Checks of the tables

The tables and scripts are in [`computations/squares/`](../../computations/squares/). The tables were found with a greedy method and CP-SAT. The checking script `check_squares.py` verifies the following without loading the search scripts. It was run on 23 December 2026, and all checks passed.

| Argument | What is checked | Result |
|---|---|---|
| `shapes` | The orbits of the 942 pairs do not overlap and exhaust all triples satisfying the conditions, for the 322 values of `m` | 104,360 triples, none missing |
| `columns` | The tables of the 941 pairs satisfy the assumptions of Lemma 3. For `q = 3` (also 5, 7, 15 for small pairs) and several `a` they give squares as in Lemma 2 | no errors |
| `special PART NPARTS` | For every one of the 942 pairs with `n ≥ 65` and every `a`, one of (C), (D), Section 4 or the table of Section 5 applies | 502,350 cases, no errors |
| `c13` | The tables for `C_k(1, 3)` and the insertion for `7 ≤ k ≤ 301` | no errors |
| `seven` | The tables for `(7, {1, 2, 3})`: the local condition on the actual circulants for `3 ≤ q ≤ 21` and all `a` | no errors |

We also made the following two checks.

- `crosscheck.py` lists, without the argument of Section 3, all connected sets to which neither (C) nor (D) applies, and searches directly for a placement of squares. For `n = 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99, 105, 117, 119, 133, 135`, the only sets without a placement were those containing `{n/7, 2n/7, 3n/7}`.
- `endtoend.py` builds the 5-class colouring for randomly chosen sets and checks the local condition at every vertex of `C_n(J)`. It held for 10 of the 12 chosen sets, and for the other 2 the search for the colouring of Lemma 1 reached its time limit.

## 7. What this proof relies on

- The statements of truth-mines #25 and #235, both verified in Lean. The statement of #25 is "the support has 4 vertices"; that the support is a square is derived in Lemma 1.
- The Python programs that enumerated the isomorphism classes for `n ≤ 63` and made the checks of Section 6.
- The written argument of Sections 2 to 5.
