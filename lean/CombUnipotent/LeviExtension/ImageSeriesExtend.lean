import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.LeviExtension.ImageSeriesBase
import CombUnipotent.LeviExtension.CompletedPathClass
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The series map extends uniquely to the image completion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial AdicCompletion

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    {ι : Type} [Fintype ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (q : MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The series map extends uniquely to the image completion. -/
theorem image_series_extend (hO : ∀ i : ι, origin Unit ℂ (q (X i)) = 0) (hL : image_equations T xs k b ≤ RingHom.ker q.toRingHom) : ∃! p : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ, ∀ f, p (image_class T xs k b f) = q f := by
  have hI : (idealOfVars ι ℂ).map q.toRingHom ≤
      RingHom.ker (origin Unit ℂ).toRingHom := image_series_base q hO
  haveI : IsAdicComplete (RingHom.ker (origin Unit ℂ).toRingHom)
      (MvPowerSeries Unit ℂ) := origin_complete
  exact completed_path_class (idealOfVars ι ℂ)
    (RingHom.ker (origin Unit ℂ).toRingHom) q
    (image_equations T xs k b) (IsNoetherian.noetherian _) hI hL

end BMSZ.Theory.LeviExtension.Effective
