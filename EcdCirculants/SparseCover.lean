import EcdCirculants.OrderCover
import EcdCirculants.SparsePack

/-!
# Checking all orders of `2 r` jumps, with pairs placed by first fit

`sweepSparseOK` is `sweepOK` with one more rule for the lists of orders that no arrangement in `X`
settles: a class of the list `G` that passes `classSparse`.  The list `W` tells which arrangement leads to
a class for these lists; its entries are found by `key`.
-/

namespace EcdCirculants

/-- Some entry `(k, p, x)` of `W` with `k = key t` leads to a class of `G`: the first `2 p` entries of the
arrangement `x` of `t` form the pairs. -/
def sparseSome (r : ℕ) (G : List (ℕ × List ℕ)) (W : List (ℕ × ℕ × List ℕ)) (t : List ℕ) : Bool :=
  ev (key t) fun k => W.any fun w => Nat.beq w.1 k && (Nat.blt 0 w.2.1 && (Nat.ble w.2.1 r &&
    (w.2.2.isPerm (List.range (2 * r)) &&
      G.contains (((arr w.2.2 t).drop (2 * w.2.1)).foldr Nat.lcm 1,
        ((arr w.2.2 t).take (2 * w.2.1)).reverse))))

/-- All checks for the order `n` and `2 r` jumps. -/
def sweepSparseOK (n r : ℕ) (D : List ℕ) (X : List (ℕ × List ℕ)) (G : List (ℕ × List ℕ))
    (W : List (ℕ × ℕ × List ℕ)) : Bool :=
  divOK n D (Nat.div n 64 + 1) && ((G.all fun K => classSparse n K) &&
    sweep D r (32 * r) (fun m t => fitSome n X m t || sparseSome r G W t) (2 * r) 0 1 [])

/-- **From the check to all graphs of order `n`.** Let the property `AvoidsTwo` be known for `2 s < 2 r`
jumps. If `sweepSparseOK` succeeds, all connected `C_n(J)` with `2 r` jumps have the property.

**検査から、位数 `n` のすべてのグラフへ。** ジャンプの数が `2 s < 2 r` の場合に、性質 `AvoidsTwo` が
分かっているとする。`sweepSparseOK` が成功すれば、`2 r` 個のジャンプを持つ連結な `C_n(J)` は、すべて
この性質を持つ。 -/
theorem avoidsTwo_of_sweepSparseOK {n r : ℕ} {D : List ℕ} {X G : List (ℕ × List ℕ)}
    {W : List (ℕ × ℕ × List ℕ)} (IH : ∀ s, 0 < s → s < r → StrongFor s) (hX : arrOK r X = true)
    (h : sweepSparseOK n r D X G W = true) {J : Finset ℕ} (hJ : GoodJumps n J)
    (hcard : J.card = 2 * r) (hr : 0 < r) (hg : Nat.gcd n (J.gcd id) = 1) : AvoidsTwo n J := by
  simp only [sweepSparseOK, Bool.and_eq_true] at h
  obtain ⟨hD, hG, hsw⟩ := h
  refine avoidsTwo_of_sweep (fun l hs hl hf => ?_) hD hsw hJ hcard hr hg
  rw [Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exact avoidsTwo_of_fitSome IH hX hs hl hf
  simp only [sparseSome, ev_eq, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    List.contains_iff_mem] at hf
  obtain ⟨⟨k, p, x⟩, -, -, h1, h2, h3, h4⟩ := hf
  rw [← hl] at h3
  have hperm := arr_perm' h3
  rw [arr_map' _ h3] at h4
  rw [← toFinset_perm hperm]
  exact avoidsTwo_of_classSparse (hs.perm hperm) (hperm.length_eq.trans hl) h2 h1 IH
    (List.all_eq_true.mp hG _ h4)

end EcdCirculants
