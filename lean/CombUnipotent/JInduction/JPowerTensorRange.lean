import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The tensor evaluations fill the entire column image. -/
theorem power_tensor_range [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d) (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U)  : Set.range (fun y : (Z ⊗[ℂ] Module.Dual ℂ U) => powerColumn d i q (biTensor S A y)) = Set.range (powerColumn d i q) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨biTensor S A y, rfl⟩
  · rintro ⟨T, rfl⟩
    obtain ⟨y, hy⟩ := (biTensor S A).toLinearEquiv.surjective T
    exact ⟨y, congrArg (powerColumn d i q) hy⟩

end BMSZ.Counting.JInduction
