import CombUnipotent.JInduction.JTensorTensor
import CombUnipotent.JInduction.JTensorPre
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Extension of tensors preserves the two actions. -/
theorem biExtension_equivariant [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (B : Representation ℂ H V) (q : B.IntertwiningMap A) (d : G × H) (y : Z ⊗[ℂ] Module.Dual ℂ U) : biExtension S A q.toLinearMap (Wreath.outer S A.dual d y) = biOperators S B d (biExtension S A q.toLinearMap y) := by
  change (biTensor S A (Wreath.outer S A.dual d y)).comp q.toLinearMap =
    biOperators S B d ((biTensor S A y).comp q.toLinearMap)
  rw [biTensor_equivariant S A d y]
  exact matrix_precompose_equivariant S A B q d (biTensor S A y)

end BMSZ.Counting.JInduction
