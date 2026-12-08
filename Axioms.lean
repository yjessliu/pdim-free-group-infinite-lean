import Pdim

#print axioms Pdim.mainClaim
#print axioms Pdim.freeGroupClaim
#print axioms Pdim.freeGroupNotAmenableClaim
#print axioms Pdim.pdim_eq_zero_of_finite

/-- The proved theorems have exactly the frozen statements. -/
example : Pdim.MainClaim := Pdim.mainClaim
example : Pdim.FreeGroupClaim := Pdim.freeGroupClaim
example : Pdim.FreeGroupNotAmenableClaim := Pdim.freeGroupNotAmenableClaim
