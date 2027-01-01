import CombUnipotent.JInduction.JPowerTensorInjective
import CombUnipotent.JInduction.JPowerImage
import CombUnipotent.JInduction.JPowerTensorRange
import CombUnipotent.JInduction.JPowerTest
import CombUnipotent.JInduction.JPowerSame
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The bivariate image of a split column quotient is exactly the operator tensor with the indicated kernel. -/
theorem power_quotient_image [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u) (D : X →ₗ[ℂ] (U →ₗ[ℂ] Z)) (s : (U →ₗ[ℂ] Z) →ₗ[ℂ] X) (hs : ∀ T, D (s T) = T)  : Function.Injective (fun y : (Z ⊗[ℂ] Module.Dual ℂ U) => powerColumn d i q (biTensor S A y)) ∧ Set.range (fun x : X => powerColumn d i q (D x)) = Set.range (fun y : (Z ⊗[ℂ] Module.Dual ℂ U) => powerColumn d i q (biTensor S A y)) ∧ (∀ x, powerColumn d i q (D x) = 0 ↔ x ∈ LinearMap.ker D) ∧ ∀ x y, powerColumn d i q (D x) = powerColumn d i q (D y) ↔ D x = D y := by
  refine ⟨power_tensor_injective S A d i q f hi hf, ?_, ?_, ?_⟩
  · exact (power_quotient_range d i q D s hs).trans (power_tensor_range S A d i q).symm
  · intro x
    exact power_quotient_zero d i q f hi hf D x
  · intro x y
    exact power_quotient_equal d i q f hi hf D x y

end BMSZ.Counting.JInduction
