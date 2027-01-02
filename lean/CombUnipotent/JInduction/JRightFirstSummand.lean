import CombUnipotent.JInduction.Passage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining
import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.JRightFirstProduct
import CombUnipotent.JInduction.JRightFirstAmbient
import CombUnipotent.JInduction.JRightFirstEmbed
import CombUnipotent.JInduction.JRightQuotModel
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Relation BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {X : Type} [AddCommGroup X] [Module ℂ X]

/-- A simple self-dual type detected modulo the strict image embeds into the right quotient. -/
theorem verma_right_detected_embedding (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] [AV.VermaNumbers Z] (u : R.weyl) (hG : R.integralGroup lam = ⊤) [FiniteDimensional ℂ X] (U : Representation ℂ R.weyl X) (hs : U.IsIrreducible) (hd : Nonempty (Representation.Equiv U.dual U)) (hz : ∀ a ∈ Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u), U.asAlgebraHom a = 0) (hn : ∃ a ∈ Submodule.map (vermaElement Z P c lam) (Z.doubleSpan P c lam u), U.asAlgebraHom a ≠ 0) : ∃ i : Representation.IntertwiningMap (U.comp (R.integralGroup lam).subtype) (Z.cellRightQuotient P c lam u), i ≠ 0 ∧ Function.Injective i := by
  have := R.root_geometry.finite
  apply right_row_embedding (R.integralGroup lam) hG U hs hd
    (Z.cellRightQuotient P c lam u)
  unfold cellRightQuotient cellRightFactor
  refine right_row_ambient (G := ↥R.weyl) (X := X)
    (Y := ↥(Coh (P.system c.χ lam))) (R.integralGroup lam)
    (rightAction P c lam) (Z.cellRightSpan P c lam u)
    (Z.cellRightStrict P c lam u) U
    (U.asAlgebraHom.toLinearMap.comp (vermaElement Z P c lam)) ?_ ?_ ?_
  · intro g y x
    exact verma_right_row_product Z P c lam u U g y x
  · intro y hy
    exact hz _ ⟨y.val, hy, rfl⟩
  · rcases hn with ⟨a, ⟨y, hy, rfl⟩, h⟩
    exact ⟨y, hy, h⟩

end BMSZ.Counting.Continuation.AV.Standards
