import EcdCirculants.Cert

/-! An example of a certificate: the 8-regular circulant `C_63(1, 2, 4, 8)` has ecd index `5`.
It lies outside Corollary 24 of Diko–Mazák only through the pairing hypothesis, and illustrates
the certificate format: one natural number per jump, four bits per vertex. -/

namespace EcdCirculants

theorem ecdIndexEq_C63_1_2_4_8 : EcdIndexEq (C 63 {1, 2, 4, 8}) 5 := by
  have := ecdIndexEq_of_check (n := 63) (List.zip [1, 2, 4, 8]
    [2529390515727480856299973640292104257278558653670915328308099091132143112304,1909122913431467274759027284179178579674755644459994358416994079778083477073,1472055506576056822103650158092123164037244028938478450823162322413228082489,961510814601491485820224729208304669745965052591170407385177265047114777448])
    ⟨by decide, by decide, by decide⟩ (by decide) (by simp) (by decide) (by decide +kernel)
  simpa using this

end EcdCirculants
