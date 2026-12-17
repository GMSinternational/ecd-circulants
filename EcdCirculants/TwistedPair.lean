import EcdCirculants.TwistedTorusSupport
import EcdCirculants.PairMap

/-!
# Twisted-torus pairs `(a, b)` with `a` a unit

Let `n = d L` with `d ≥ 3` odd and `L ≥ 5` odd, `a` coprime to `n`, and `b ≡ a d w (mod n)` with
`0 < w ≤ L` coprime to `L`.  Then the 4-regular circulant on the pair `(a, b)` has a local
3-colouring whose class `2` lies on at most `8` vertices: the image of `ttColouring` on
`(1, d w)` under multiplication by `a`.
-/

namespace EcdCirculants

/-- **Twisted-torus pairs.** -/
theorem exists_pairColouring_twisted {d L a b w : ℕ} [NeZero (d * L)] (hd : 3 ≤ d)
    (hdo : d % 2 = 1) (hL : 5 ≤ L) (hLo : L % 2 = 1) (hw0 : 0 < w) (hw : w ≤ L)
    (hwL : Nat.Coprime w L) (hcop : Nat.Coprime a (d * L)) (hab : a ≠ b)
    (hb : ((b : ℕ) : ZMod (d * L)) = (a : ZMod (d * L)) * ((d * w : ℕ) : ZMod (d * L))) :
    ∃ S : Finset (ZMod (d * L)), S.card ≤ 8 ∧ Nonempty (PairColouring (d * L) (a, b) S) := by
  classical
  have : NeZero L := ⟨by lia⟩
  have hne : (1 : ℕ) ≠ d * w := by
    have : d ≤ d * w := Nat.le_mul_of_pos_right _ hw0
    lia
  set c : ℕ := ((w : ZMod L)⁻¹).val with hc
  have hwc : (w : ZMod L) * c = 1 := by
    rw [hc, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one w hwL
  let u : (ZMod (d * L))ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod (d * L)) = a := ZMod.coe_unitOfCoprime a hcop
  refine ⟨_, Finset.card_image_le.trans (ttColouring_support_card hd hdo hL hLo hw hwc),
    ⟨(ttColouring hd hdo hL hLo hw0 hw hwc).scale hne hab u ?_ ?_⟩⟩
  · rw [hu]; simp
  · rw [hu, hb]

end EcdCirculants
