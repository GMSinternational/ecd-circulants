import EcdCirculants.Quotient

/-!
# Placing the class 2 of each component separately

Over `ℤ_d` with `d = g m`, the pair `(g a, g b)` splits into `g` copies of `C_m(a, b)`.  Copy `i`
gets a given colouring of `C_m(a, b)` translated by `t i` (`exists_placed`).  When this is done
for two pairs with possibly different `g`, and the resulting classes 2 do not meet, every
`C_n` with `d ∣ n` whose jumps reduce to the two pairs modulo `d` has ecd index 5
(`ecdIndexEq_two_of_placement`).  This is Lemma 2 of `docs/r2/`, given the colourings of the
components.
-/

namespace EcdCirculants

/-- Copies of a colouring of `C_m(a, b)`, copy `i` translated by `t i`, on `ℤ_d` with `d = g m`. -/
theorem exists_placed {d g m a b : ℕ} [NeZero d] (h : d = g * m) (hab : a ≠ b)
    {S : Finset (ZMod m)} (F : PairColouring m (a, b) S) (t : ℕ → ZMod m) :
    Nonempty (PairColouring d (g * a, g * b)
      (Finset.univ.filter fun w : ZMod d =>
        ((w.val / g : ℕ) : ZMod m) - t (w.val % g) ∈ S)) := by
  classical
  subst h
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => NeZero.ne (g * m) (by simp [h0])
  have L := PairColouring.lift hg (fun i => S.image (· + t i)) (fun i => F.translate hab (t i))
  have hs : (Finset.univ.filter fun w : ZMod (g * m) =>
      liftPos g m w ∈ S.image (· + t (liftIdx g m w))) =
      Finset.univ.filter fun w : ZMod (g * m) =>
        ((w.val / g : ℕ) : ZMod m) - t (w.val % g) ∈ S := by
    refine Finset.filter_congr fun w _ => ?_
    simp only [Finset.mem_image, liftPos, liftIdx]
    exact ⟨fun ⟨z, hz, hzw⟩ => by rwa [← hzw, add_sub_cancel_right],
      fun hw => ⟨_, hw, sub_add_cancel _ _⟩⟩
  exact ⟨hs ▸ L⟩

/-- **Placing the third classes in a quotient.** Let `d = g m = h k` and `d ∣ n`. Suppose that
`C_m(a, b)` and `C_k(p, q)` have local 3-colourings with class 2 in `S` and `T`. Translate them by
`t i` on the copy `i < g` of the first and by `s i` on the copy `i < h` of the second. If no
vertex of `ℤ_d` lies in both translated classes, and the four jumps agree modulo `d` with
`g a, g b, h p, h q`, then the ecd index of `C_n` is 5.

**商の上で第3の類を並べる。** `d = g m = h k`、`d ∣ n` とする。`C_m(a, b)` と `C_k(p, q)` に、類2が
`S` と `T` に収まる局所的な3色の彩色があるとする。前者の `i` 番目の写しを `t i`、後者の `i` 番目の
写しを `s i` だけ平行移動する。移動した2つの類2の両方に入る `ℤ_d` の頂点がなく、4つのジャンプが
`d` を法として `g a, g b, h p, h q` と等しいなら、`C_n` の ecd 指数は5である。 -/
theorem ecdIndexEq_two_of_placement {n d g m h k a b p q a' b' p' q' : ℕ} [NeZero n] [NeZero d]
    (hd : d ∣ n) (h1 : d = g * m) (h2 : d = h * k) (hab : a ≠ b) (hpq : p ≠ q)
    {S : Finset (ZMod m)} {T : Finset (ZMod k)}
    (F : PairColouring m (a, b) S) (G : PairColouring k (p, q) T)
    (t : ℕ → ZMod m) (s : ℕ → ZMod k)
    (hdisj : ∀ x < d, ((x / g : ℕ) : ZMod m) - t (x % g) ∈ S →
      ((x / h : ℕ) : ZMod k) - s (x % h) ∉ T)
    (ha : (a' : ZMod d) = (g * a : ℕ)) (hb : (b' : ZMod d) = (g * b : ℕ))
    (hp : (p' : ZMod d) = (h * p : ℕ)) (hq : (q' : ZMod d) = (h * q : ℕ))
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))
    (hJ : GoodJumps n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))) :
    EcdIndexEq (C n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1
      else (![(a', b'), (p', q')] x.1).2))) 5 := by
  have hg : g ≠ 0 := fun h0 => NeZero.ne d (by simp [h1, h0])
  have hh : h ≠ 0 := fun h0 => NeZero.ne d (by simp [h2, h0])
  obtain ⟨F'⟩ := exists_placed h1 hab F t
  obtain ⟨G'⟩ := exists_placed h2 hpq G s
  refine ecdIndexEq_two_of_quotient hd F' G' ?_
    (fun e => hab (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) e))
    (fun e => hpq (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hh) e)) ha hb hp hq hinj hJ
  rw [Finset.disjoint_left]
  intro w hw hw'
  exact hdisj w.val (ZMod.val_lt w) (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hw').2

end EcdCirculants
