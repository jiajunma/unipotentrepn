import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularOmegaPoint
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Postcomposition and the vector-point formula give the translate identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]

/-- Postcomposition and the vector-point formula give the translate identity. -/
theorem regular_omega_translate (χ : A →ₐ[ℂ] Ω) (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ Effective.regular A M)
    (x : Ω ⊗[ℂ] M) {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z] (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Z) :
    regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω x)) =
      q ((regularOperator (regularPointMap χ M) T) x) := by
  calc
    regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω x)) =
        q (regularOmegaPoint χ (Ω ⊗[ℂ] M)
          (fun g ↦ (T g).baseChange Ω x)) :=
      regular_omega_post χ q (regular_omega_vector_mem T hT x)
    _ = q ((regularOperator (regularPointMap χ M) T) x) := by
      rw [regular_omega_vector_point χ T hT x]

end BMSZ.Theory.LeviExtension.CompactBase
