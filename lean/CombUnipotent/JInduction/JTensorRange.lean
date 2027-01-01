import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The extended tensor range equals the full precomposition range. -/
theorem biExtension_range [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) : LinearMap.range (biExtension S A q) = LinearMap.range (LinearMap.lcomp ℂ Z q) := by
  apply le_antisymm
  · rintro f ⟨x, rfl⟩
    exact ⟨(biTensor S A).toLinearEquiv x, rfl⟩
  · rintro f ⟨L, rfl⟩
    obtain ⟨x, hx⟩ := (biTensor S A).toLinearEquiv.surjective L
    refine ⟨x, ?_⟩
    change (LinearMap.lcomp ℂ Z q) ((biTensor S A).toLinearEquiv x) =
      (LinearMap.lcomp ℂ Z q) L
    rw [hx]

end BMSZ.Counting.JInduction
