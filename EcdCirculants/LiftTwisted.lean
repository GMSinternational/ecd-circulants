import EcdCirculants.LiftMain
import EcdCirculants.TwistedColumn

/-!
# Theorem 8: a twisted-torus pair whose `d` is the gcd of the disconnected pair

Let `n = d L`.  A twisted-torus pair `(a, b)` (`b ≡ a d w`) has at most 3 vertices of class `2` in
each residue class mod `d` (`ttColouring_mul_col_card`).  The `d` copies of `C_L(a', b')` (units
mod `L`, class `2` on a 4-cycle) can then be placed separately as soon as `3 · 4 < L`.
-/

namespace EcdCirculants

/-- **Theorem 8 (`r = 2`).** Let `n = d L` with odd `d ≥ 3` and odd `L ≥ 13`. A twisted-torus pair
`(a, b)` (`b ≡ a d w`) together with a pair `(d a', d b')`, where `a'` and `b'` are units mod `L`,
gives ecd index 5.

**定理8（`r = 2`）。** `n = d L` とし、`d ≥ 3` と `L ≥ 13` は奇数とする。ねじれた円環の対
`(a, b)`（`b ≡ a d w`）と、`L` を法として可逆な `a'`、`b'` による対 `(d a', d b')` からなる
巡回グラフの ecd 指数は5である。 -/
theorem ecdIndexEq_of_twisted_and_disconnected_units {d L a b w a' b' : ℕ} [NeZero L]
    [NeZero (d * L)] (hd : 3 ≤ d) (hdo : d % 2 = 1) (hL : 13 ≤ L) (hLo : L % 2 = 1)
    (hw0 : 0 < w) (hw : w ≤ L) (hwL : Nat.Coprime w L) (hcop : Nat.Coprime a (d * L))
    (hab : a ≠ b)
    (hb : ((b : ℕ) : ZMod (d * L)) = (a : ZMod (d * L)) * ((d * w : ℕ) : ZMod (d * L)))
    (hab' : a' ≠ b') (ha' : Nat.Coprime a' L) (hb' : Nat.Coprime b' L)
    (ha1 : 0 < a') (ha2 : 2 * a' < L) (hb1 : 0 < b') (hb2 : 2 * b' < L)
    (hinj : Function.Injective (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (d * a', d * b')] x.1).1 else (![(a, b), (d * a', d * b')] x.1).2))
    (hJ : GoodJumps (d * L) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (d * a', d * b')] x.1).1 else (![(a, b), (d * a', d * b')] x.1).2))) :
    EcdIndexEq (C (d * L) (Finset.univ.image (fun x : Fin 2 × Bool =>
      if x.2 then (![(a, b), (d * a', d * b')] x.1).1
      else (![(a, b), (d * a', d * b')] x.1).2))) 5 := by
  classical
  have hne : (1 : ℕ) ≠ d * w := by
    have : d ≤ d * w := Nat.le_mul_of_pos_right _ hw0
    lia
  set c : ℕ := ((w : ZMod L)⁻¹).val with hc
  have hwc : (w : ZMod L) * c = 1 := by
    rw [hc, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one w hwL
  let u : (ZMod (d * L))ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod (d * L)) = a := ZMod.coe_unitOfCoprime a hcop
  have F₀ := (ttColouring hd hdo (by lia) hLo hw0 hw hwc).scale hne hab u (by rw [hu]; simp)
    (by rw [hu, hb])
  have F₁ := colourPair (n := L) hab' (ZMod.unitOfCoprime a' ha') (ZMod.unitOfCoprime b' hb')
    (ZMod.coe_unitOfCoprime _ _) (ZMod.coe_unitOfCoprime _ _) ha1 ha2 hb1 hb2 (by lia) hLo
  refine ecdIndexEq_two_of_lift (by lia) hab' F₀ F₁ (fun i => ?_) hinj hJ
  have h4 : ({0, (a' : ZMod L), (a' : ZMod L) + b', (b' : ZMod L)} : Finset (ZMod L)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have h3 := ttColouring_mul_col_card (a := a) hd hdo (by lia) hLo hw hwc hcop i
  simp only [hu]
  calc _ ≤ 3 * 4 := Nat.mul_le_mul (Finset.card_image_le.trans h3) h4
    _ < L := by lia

end EcdCirculants
