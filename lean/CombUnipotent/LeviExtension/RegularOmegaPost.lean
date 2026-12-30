import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.RegularOmegaScalar
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Ω-linear postcomposition commutes with regularOmegaPoint on regular functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- Ω-linear postcomposition commutes with regularOmegaPoint on regular functions. -/
theorem regular_omega_post {W : Type} [AddCommGroup W] [Module ℂ W] [Module Ω W]
    [IsScalarTower ℂ Ω W] (χ : A →ₐ[ℂ] Ω) (L : Z →ₗ[Ω] W) {f : G → Z}
    (hf : f ∈ regular A Z) :
    regularOmegaPoint χ W (fun g ↦ L (f g)) = L (regularOmegaPoint χ Z f) := by
  let S_Z : Ω ⊗[ℂ] Z →ₗ[ℂ] Z :=
    ((LinearMap.id : Z →ₗ[ℂ] Z).liftBaseChange Ω).restrictScalars ℂ
  let S_W : Ω ⊗[ℂ] W →ₗ[ℂ] W :=
    ((LinearMap.id : W →ₗ[ℂ] W).liftBaseChange Ω).restrictScalars ℂ
  let ℓ := L.restrictScalars ℂ
  let B := (ℓ.baseChange Ω).restrictScalars ℂ
  have hSZ (r : Ω) (z : Z) : S_Z (r ⊗ₜ[ℂ] z) = r • z := by
    simp [S_Z]
  have hSW (r : Ω) (w : W) : S_W (r ⊗ₜ[ℂ] w) = r • w := by
    simp [S_W]
  have hB (r : Ω) (z : Z) :
      B (r ⊗ₜ[ℂ] z) = r ⊗ₜ[ℂ] ℓ z := by
    simp [B]
  have hnat (t : Ω ⊗[ℂ] Z) : S_W (B t) = L (S_Z t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul r z =>
        rw [hB, hSW, hSZ]
        simp [ℓ]
    | add x y hx hy => simp [hx, hy]
  have hp := regular_point_post χ ℓ hf
  have hpL : regularPointMap χ W (fun g ↦ L (f g)) =
      ℓ.baseChange Ω (regularPointMap χ Z f) := hp
  change S_W (regularPointMap χ W (fun g ↦ L (f g))) =
    L (S_Z (regularPointMap χ Z f))
  rw [hpL]
  simpa [B] using hnat (regularPointMap χ Z f)

end BMSZ.Theory.LeviExtension.CompactBase
