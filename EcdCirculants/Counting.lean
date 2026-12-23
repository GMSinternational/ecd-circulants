import EcdCirculants.Placement

/-!
# Placing the third classes by counting

Lemma 3 of `docs/r2/`.  Let `d = g m = h k` with `g ≤ h`.  Put the first colouring on every copy
`i < g` without translation.  Each point of its class 2 then has the form `i + g z` with `z ∈ S`,
so a residue class modulo `h` contains at most `|S|` such points, one for each `z`.  If
`|S| |T| < k`, every copy of the second colouring has a translate that avoids them.
-/

namespace EcdCirculants

/-- Counting step: in the residue class of `r` modulo `h`, some translate of `T` avoids the points
`x < d` with `x / g ∈ S`. -/
lemma exists_shift_of_card {d g m h k : ℕ} [NeZero m] [NeZero k] (h1 : d = g * m)
    (hg : 0 < g) (hgh : g ≤ h) (S : Finset (ZMod m)) (T : Finset (ZMod k))
    (hST : S.card * T.card < k) (r : ℕ) :
    ∃ s : ZMod k, ∀ x < d, x % h = r → ((x / g : ℕ) : ZMod m) ∈ S →
      ((x / h : ℕ) : ZMod k) - s ∉ T := by
  classical
  let B : Finset ℕ := (Finset.range d).filter fun x => x % h = r ∧ ((x / g : ℕ) : ZMod m) ∈ S
  have hB : B.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun x => ((x / g : ℕ) : ZMod m))
      (fun x hx => (Finset.mem_filter.mp hx).2.2) ?_
    intro x hx y hy hxy
    obtain ⟨hx1, hx2, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy1, hy2, -⟩ := Finset.mem_filter.mp hy
    have hxd : x / g < m := Nat.div_lt_of_lt_mul (h1 ▸ Finset.mem_range.mp hx1)
    have hyd : y / g < m := Nat.div_lt_of_lt_mul (h1 ▸ Finset.mem_range.mp hy1)
    have hq : x / g = y / g := by
      have := congrArg ZMod.val hxy
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hxd, Nat.mod_eq_of_lt hyd] using this
    have hx3 := Nat.div_add_mod x g
    have hy3 := Nat.div_add_mod y g
    have hx4 := Nat.mod_lt x hg
    have hy4 := Nat.mod_lt y hg
    rw [hq] at hx3
    have hmod : x ≡ y [MOD h] := hx2.trans hy2.symm
    rcases le_total x y with hle | hle
    · have := (Nat.modEq_iff_dvd' hle).mp hmod
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    · have := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
  let bad : Finset (ZMod k) := (B ×ˢ T).image fun p => ((p.1 / h : ℕ) : ZMod k) - p.2
  have hbad : bad.card < Fintype.card (ZMod k) := by
    rw [ZMod.card]
    calc bad.card ≤ (B ×ˢ T).card := Finset.card_image_le
      _ = B.card * T.card := Finset.card_product _ _
      _ ≤ S.card * T.card := Nat.mul_le_mul_right _ hB
      _ < k := hST
  obtain ⟨s, hs⟩ : ∃ s, s ∉ bad := by
    by_contra hall
    exact absurd (Finset.card_eq_iff_eq_univ bad |>.mpr
      (Finset.eq_univ_iff_forall.mpr fun s => not_not.mp fun h => hall ⟨s, h⟩))
      hbad.ne
  refine ⟨s, fun x hx hr hxS hxT => hs ?_⟩
  refine Finset.mem_image.mpr ⟨(x, ((x / h : ℕ) : ZMod k) - s), ?_, by simp⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hr, hxS⟩, hxT⟩

/-- **Two pairs with large components.** Let `d = g m = h k` with `g ≤ h`, and `d ∣ n`. Suppose
that `C_m(a, b)` and `C_k(p, q)` have local 3-colourings with class 2 in `S` and `T`, and
`|S| |T| < k`. If the four jumps agree modulo `d` with `g a, g b, h p, h q`, the ecd index of
`C_n` is 5. With supports of 4 points the condition is `k > 16`.

**成分の大きい2つの対。** `d = g m = h k`（`g ≤ h`）、`d ∣ n` とする。`C_m(a, b)` と `C_k(p, q)` に、
類2が `S` と `T` に収まる局所的な3色の彩色があり、`|S| |T| < k` とする。4つのジャンプが `d` を
法として `g a, g b, h p, h q` と等しいなら、`C_n` の ecd 指数は5である。台が4点なら、条件は
`k > 16` である。 -/
theorem ecdIndexEq_two_of_card {n d g m h k a b p q a' b' p' q' : ℕ} [NeZero n] [NeZero d]
    [NeZero m] [NeZero k]
    (hd : d ∣ n) (h1 : d = g * m) (h2 : d = h * k) (hgh : g ≤ h) (hab : a ≠ b) (hpq : p ≠ q)
    {S : Finset (ZMod m)} {T : Finset (ZMod k)}
    (F : PairColouring m (a, b) S) (G : PairColouring k (p, q) T)
    (hST : S.card * T.card < k)
    (ha : (a' : ZMod d) = (g * a : ℕ)) (hb : (b' : ZMod d) = (g * b : ℕ))
    (hp : (p' : ZMod d) = (h * p : ℕ)) (hq : (q' : ZMod d) = (h * q : ℕ))
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))
    (hJ : GoodJumps n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1 else (![(a', b'), (p', q')] x.1).2))) :
    EcdIndexEq (C n (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a', b'), (p', q')] x.1).1
      else (![(a', b'), (p', q')] x.1).2))) 5 := by
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => NeZero.ne d (by simp [h1, h0])
  choose s hs using exists_shift_of_card h1 hg hgh S T hST
  exact ecdIndexEq_two_of_placement hd h1 h2 hab hpq F G (fun _ => 0) s
    (fun x hx hxS => hs (x % h) x hx rfl (by simpa using hxS)) ha hb hp hq hinj hJ

end EcdCirculants
