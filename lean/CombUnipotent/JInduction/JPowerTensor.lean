import CombUnipotent.JInduction.JPowerColumn
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The test of an elementary operator tensor is a separated product. -/
theorem power_column_tensor [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (z : Z) (l : Module.Dual ℂ U) (ν : Module.Dual ℂ E) (x : E) : powerColumn d i q (biTensor S A (z ⊗ₜ[ℂ] l)) ν x = l (q (homogeneousInput d ν)) * (i z).val x := by
  rw [power_column_apply, biTensor_pure S A z l, map_smul]
  rfl

end BMSZ.Counting.JInduction
