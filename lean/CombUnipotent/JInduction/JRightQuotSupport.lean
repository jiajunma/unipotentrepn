import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JRightQuotLiftRight
import CombUnipotent.JInduction.JDualWitness
import CombUnipotent.JInduction.JDualVector
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Full integral right quotient constituents have supported duals. -/
theorem verma_right_quotient_supported (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) [FiniteDimensional ℂ X] (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (i : Representation.IntertwiningMap (U.comp (R.integralGroup lam).subtype) (Z.cellRightQuotient P c lam u)) (hi : i ≠ 0) : (∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), U.dual.asAlgebraHom a ≠ 0) := by
  obtain ⟨j, hj, him⟩ := verma_right_quotient_lift Z P c lam u (U.comp (R.integralGroup lam).subtype) i hi
  obtain ⟨q, hq, hd⟩ := verma_right_dual_witness Z P c lam hG U hU j hj
  obtain ⟨x, hx⟩ := right_dual_vector U hU
  exact ⟨vermaElement Z P c lam (j x), ⟨j x, him x, rfl⟩, hd x hx⟩

end BMSZ.Counting.Continuation.AV.Standards
