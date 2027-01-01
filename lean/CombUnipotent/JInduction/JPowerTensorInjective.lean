import CombUnipotent.JInduction.JPowerDetect
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The operator tensor test is injective. -/
theorem power_tensor_injective [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (f : U →ₗ[ℂ] Powers.space (E := E) ⊤ d) (hi : Function.Injective i) (hf : ∀ u, q (f u) = u)  : Function.Injective (fun y : (Z ⊗[ℂ] Module.Dual ℂ U) => powerColumn d i q (biTensor S A y)) := by
  intro y₁ y₂ h
  apply (biTensor S A).toLinearEquiv.injective
  exact power_column_injective d i q f hi hf h

end BMSZ.Counting.JInduction
