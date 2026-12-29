import CombUnipotent.Annihilator.FamilyOrbit

/-! # Orbit equality from closure equality alone -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [Pr : BMSZ.LocalAssumptions.PrimitiveOrbit D]


/-- Separation is the only geometric input beyond the existence of
the primitive orbit. In particular the slice dimension is unnecessary. -/
theorem orbit_of_closure (sep : D.OrbitSeparation) (u v : R.weyl)
    (h : Z.support P c lam u = Z.support P c lam v) :
    Z.supportOrbit P c lam v = Z.supportOrbit P c lam u := by
  rw [Z.orbit_spec,Z.orbit_spec] at h
  apply sep B.reductive _ _ h.symm.le
  exact congrArg DualSpace.dim h.symm

theorem orbit_of_cell [Tw : BMSZ.LocalAssumptions.Twisting Z]
    [Rm : BMSZ.LocalAssumptions.RootImages R] (sep : D.OrbitSeparation) (u v : R.weyl)
    (h : v ∈ Z.doubleCell P c lam u) :
    Z.supportOrbit P c lam v = Z.supportOrbit P c lam u :=
  Z.orbit_of_closure P c lam sep u v (Z.double_AV P c lam u v h)


end Standards
end BMSZ.Counting.Continuation.AV
