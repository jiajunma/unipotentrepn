import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.LeviExtension.ImageSeriesOrigin
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The image of the variable ideal is contained in the origin kernel -/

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

/-- The image of the variable ideal is contained in the origin kernel. -/
theorem image_series_base (hO : ∀ i, origin Unit ℂ (q (X i)) = 0) :
    (idealOfVars ι ℂ).map q.toRingHom ≤ RingHom.ker (origin Unit ℂ).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  have hp0 : MvPolynomial.aeval (fun _ : ι ↦ (0 : ℂ)) p = 0 :=
    (variables_test p).mp hp
  have heval : origin Unit ℂ (q p) =
      MvPolynomial.aeval (fun _ : ι ↦ (0 : ℂ)) p := by
    simpa using DFunLike.congr_fun (image_series_origin q hO) p
  change origin Unit ℂ (q p) = 0
  exact heval.trans hp0

end BMSZ.Theory.LeviExtension.Effective
