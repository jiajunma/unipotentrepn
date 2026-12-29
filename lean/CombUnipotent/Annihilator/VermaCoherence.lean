import CombUnipotent.Annihilator.TensorCharacter
import CombUnipotent.Annihilator.ActionDescent
import CombUnipotent.Annihilator.RootGeometry

/-! # The character algebra and the coherent families in Counting (3.4) -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y)

variable (P : Products T Y.obj)

include Z in
theorem module_law : P.ModuleLaw :=
  action_descent (R.character Y) Z.faithful_character (Flag.Roots.shifts Q)
    T.character P.tensor (Z.tensor_character P)

theorem verma_coherent (c : Central R) (lam : B.Weight) (ho : CentreOrbits R) (w : R.weyl) :
    IsCoherent (P.system c.χ lam) (fun q ↦ Z.verma (w.val (lam + q.val))) :=
  Z.coherent P c lam ho T.invariantCharacters (Z.tensor_identity P) w

theorem triangular_centre (h : CentreTheorem R) : Z.Triangular := by
  have := R.root_geometry.finite
  exact Z.triangular_of_centre h

theorem highest_characters (h : CentreTheorem R) :
    BMSZ.LocalAssumptions.HighestCharacters Z where
  classification := Z.classification_all
  triangular := Z.triangular_centre h
  tensor := fun P ↦ Z.tensor_identity P

theorem verma_basis (c : Central R) (lam : B.Weight)
    (hc : CentreTheorem R) (ha : OrbitCharacters T) :
    Nonempty (StandardBasis (R := R) (Q := Q) (P.system c.χ lam) lam Z.verma) :=
  Z.standard_basis P c lam R.root_geometry hc ha (Z.tensor_identity P)

include Z in
theorem evaluate_regular (c : Central R) (lam : B.Weight)
    (hc : CentreTheorem R) (ha : OrbitCharacters T)
    (q : Q.Q) (hr : R.RegularWeight (lam + q.val)) :
    Function.Bijective ((P.system c.χ lam).evaluation q) :=
  Z.regular_evaluation P c lam hc.2 T.invariantCharacters (Z.tensor_identity P)
    R.root_geometry (Z.classification_all c) (Z.triangular_centre hc) ha q hr


end Standards
end BMSZ.Counting.Continuation.AV
