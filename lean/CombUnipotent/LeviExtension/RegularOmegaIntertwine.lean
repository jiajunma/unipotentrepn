import CombUnipotent.LeviExtension.RegularOmegaResidual
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Pointwise intertwining implies vanishing of the evaluated residual -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z] [IsScalarTower ℂ Ω Z]

/-- Pointwise intertwining implies vanishing of the evaluated residual. -/
theorem regular_omega_intertwine (χ : A →ₐ[ℂ] Ω) (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ Effective.regular A M)
    (R : G → End ℂ Y)
    (hR : ∀ y : Y, (fun g ↦ R g y) ∈ Effective.regular A Y)
    (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Z) (l : (Ω ⊗[ℂ] Y) →ₗ[Ω] Ω)
    (x : Ω ⊗[ℂ] Y) (z m : Ω ⊗[ℂ] M)
    (h : ∀ g : G, q ((T g).baseChange Ω z) =
      l ((R g).baseChange Ω x) • q ((T g).baseChange Ω m)) :
    q ((regularOperator (regularPointMap χ M) T)
      (z - l ((regularOperator (regularPointMap χ Y) R) x) • m)) = 0 := by
  have hres := regular_omega_residual χ T hT R hR q l x z m h
  simp only [map_sub, map_smul]
  rw [hres]
  exact sub_self _

end BMSZ.Theory.LeviExtension.CompactBase
