import CombUnipotent.Annihilator.Numerator

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- The Verma coordinate vector as an element of the ambient Weyl group algebra. -/
def vermaElement (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)
    (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] :
    Coh (P.system c.χ lam) →ₗ[ℂ] MonoidAlgebra ℂ R.weyl :=
  (Z.basis P c lam).b.constr ℂ (fun w => MonoidAlgebra.single w (1 : ℂ))

end BMSZ.Counting.Continuation.AV.Standards
