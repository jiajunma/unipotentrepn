import CombUnipotent.Annihilator.AllWeights

/-! # All simple classes of a regular central block -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)
variable (c : Central R) (g : RootGeometry R) (h : CentreOrbits R)
    (ν : B.Weight) (hr : R.RegularWeight ν)

def regularSimples : Basis R.weyl ℂ (Products.block Y.obj (c.χ ν)) :=
  let U := Products.block Y.obj (c.χ ν)
  basisIn (V := U) (U := KGroup I) (irrBasis I) (Z.orbit c g (Z.classification_all c) ν hr)
    U.subtype U.subtype_injective (U.range_subtype.trans (Z.block c h g (Z.classification_all c) ν hr))

theorem regularSimples_apply (w : R.weyl) :
    (Z.regularSimples c g h ν hr w).val = Z.simple (w.val ν) := by
  let U := Products.block Y.obj (c.χ ν)
  exact basisIn_apply (V := U) (U := KGroup I) (irrBasis I)
    (Z.orbit c g (Z.classification_all c) ν hr) U.subtype U.subtype_injective
    (U.range_subtype.trans (Z.block c h g (Z.classification_all c) ν hr)) w


end Standards
end BMSZ.Counting.Continuation.AV
