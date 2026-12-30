import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Compose regular base-change vector functions with q -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z] [IsScalarTower ℂ Ω Z]

/-- Compose regular base-change vector functions with q. -/
theorem regular_omega_restriction
    (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (x : Ω ⊗[ℂ] M)
    (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Z) :
    (fun g ↦ q ((T g).baseChange Ω x)) ∈ regular A Z := by
  have hx := regular_omega_vector_mem T hT x
  exact regular_post hx (q.restrictScalars ℂ)

end BMSZ.Theory.LeviExtension.CompactBase
