import CombUnipotent.LeviExtension.AffinePathValue
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # Affine path values differ by the pure tensor read -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)
    {S Ω : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (p : B →ₐ[ℂ] S) (j : S →ₐ[ℂ] Ω)

/-- Affine path values differ by the pure tensor read. -/
theorem affine_path_difference (hp : ∀ f : MvPolynomial ι ℂ, p (a f) = q f) (Y : Ω ⊗[ℂ] X) :
    (∀ l : Dual ℂ X, j (p ((a.comp (centeredChartShift b (u, 0))) (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l Y) ↔
      (∀ l : Dual ℂ X, j (q (matrixChartPolynomial b (matrixChartEntry U (some l)))) = read l (Y - ((1 : Ω) ⊗ₜ[ℂ] (u : X)))) := by
  constructor
  · intro h l
    have hl := h l
    rw [affine_path_value U b u a q p j hp l] at hl
    rw [map_sub, eq_sub_iff_add_eq]
    exact hl
  · intro h l
    rw [affine_path_value U b u a q p j hp l]
    have hl := h l
    rw [map_sub] at hl
    exact eq_sub_iff_add_eq.mp hl

end BMSZ.Theory.LeviExtension.Effective
