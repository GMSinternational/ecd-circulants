import EcdCirculants.Cert

/-! A certificate (2026-12-19) for `C_77(1, 11, 22, 33)`, of the type that the two-pair lift does
not reach (every pairing has a disconnected pair with copies of order 7, and in the copies holding
three class-2 vertices of the twisted-torus colouring no 3-ecd of `C_7(a', b')` avoids them).
Found by CP-SAT with the colourings of the pairs `(1, 11)` and `(22, 33)` both free and their class-2
vertex sets disjoint (`computations/conjS/twopair_cert.py`); the first pair uses class 2 on 4 vertices.
A single instance, not a general construction. -/

namespace EcdCirculants

theorem ecdIndexEq_C77_1_11_22_33 : EcdIndexEq (C 77 [1, 11, 22, 33].toFinset) 5 :=
  ecdIndexEq_of_certOK 77 [1, 11, 22, 33]
    [71560340132398412476358634449261367378107924939066745161867901700371443806695936283366331169, 35028527007702867163506536556964248277572493169654969553268195962497126766919995337102991363, 174105633158455764843357687918528633790734925801058544624460812483598941371196280210532424008, 143407297507863453136767209816576510987716938821544420755829671047079833572884931221787003017]
    (by decide +kernel)

end EcdCirculants
