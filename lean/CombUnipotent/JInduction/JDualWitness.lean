import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import CombUnipotent.JInduction.JDualSplit
import CombUnipotent.JInduction.JDualRead
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- One equivariant retraction detects the Verma element of every nonzero vector in the right simple type. -/
theorem verma_right_dual_witness (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (hG : R.integralGroup lam = ⊤) (U : Representation ℂ R.weyl X) (hU : U.IsIrreducible) (i : Representation.IntertwiningMap (U.comp (R.integralGroup lam).subtype) (rightAction P c lam)) (hi : i ≠ 0) : ∃ q : (rightAction P c lam).IntertwiningMap (U.comp (R.integralGroup lam).subtype), (∀ x, q (i x) = x) ∧ ∀ x, x ≠ 0 → U.dual.asAlgebraHom (vermaElement Z P c lam (i x)) ≠ 0 := by
  have := R.root_geometry.finite
  obtain ⟨q, hq⟩ := right_dual_split (Y := ↥(Coh (P.system c.χ lam)))
    (R.integralGroup lam) hG U hU (rightAction P c lam) i hi
  refine ⟨q, hq, ?_⟩
  intro x hx
  apply verma_right_dual_read Z P c lam hG U q (i x)
  simpa only [hq x] using hx

end BMSZ.Counting.Continuation.AV.Standards
