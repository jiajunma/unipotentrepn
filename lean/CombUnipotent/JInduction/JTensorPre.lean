import CombUnipotent.JInduction.JTensorOperator
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Precomposition by an equivariant map intertwines both product actions. -/
theorem matrix_precompose_equivariant (S : Representation ℂ G Z) (A : Representation ℂ H U) (B : Representation ℂ H V) (q : B.IntertwiningMap A) (d : G × H) (T : U →ₗ[ℂ] Z) : (biOperators S A d T).comp q.toLinearMap = biOperators S B d (T.comp q.toLinearMap) := by
  ext v
  simp only [LinearMap.comp_apply, biOperators_apply]
  change S d.1 (T (A d.2⁻¹ (q v))) = S d.1 (T (q (B d.2⁻¹ v)))
  rw [IntertwiningMap.isIntertwining B A q d.2⁻¹ v]

end BMSZ.Counting.JInduction
