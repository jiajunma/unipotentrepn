import CombUnipotent.LeviExtension.PencilTangentProduct
import CombUnipotent.LeviExtension.CayleyPathZero
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! # The evaluation–derivative pair defines the required algebra homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

/-- The evaluation–derivative pair defines the required algebra homomorphism. -/
theorem pencil_tangent_map : ∃ u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ, ∀ f, u f = (fun f : MvPowerSeries Unit ℂ ↦ ((origin Unit ℂ f, origin Unit ℂ (pderiv () f)) : TrivSqZeroExt ℂ ℂ)) f := by
  refine ⟨{
    toFun := fun f =>
      ((origin Unit ℂ f, origin Unit ℂ (pderiv () f)) : TrivSqZeroExt ℂ ℂ),
    map_one' := ?_,
    map_mul' := ?_,
    map_zero' := ?_,
    map_add' := ?_,
    commutes' := ?_
  }, ?_⟩
  · apply TrivSqZeroExt.ext
    · exact map_one (origin Unit ℂ)
    · change origin Unit ℂ (pderiv () (1 : MvPowerSeries Unit ℂ)) = 0
      rw [pderiv_one, map_zero]
  · intro f g
    apply TrivSqZeroExt.ext
    · exact map_mul (origin Unit ℂ) f g
    · change origin Unit ℂ (pderiv () (f * g)) = _
      rw [pencil_tangent_product] <;> (first | rfl | ring)
  · apply TrivSqZeroExt.ext
    · exact map_zero (origin Unit ℂ)
    · change origin Unit ℂ (pderiv () (0 : MvPowerSeries Unit ℂ)) = 0
      simp only [map_zero]
  · intro f g
    apply TrivSqZeroExt.ext
    · exact map_add (origin Unit ℂ) f g
    · change origin Unit ℂ (pderiv () (f + g)) =
        origin Unit ℂ (pderiv () f) + origin Unit ℂ (pderiv () g)
      simp only [map_add]
  · intro c
    apply TrivSqZeroExt.ext
    · change origin Unit ℂ (algebraMap ℂ (MvPowerSeries Unit ℂ) c) = c
      simpa using (origin Unit ℂ).commutes c
    · change origin Unit ℂ (pderiv () (MvPowerSeries.C c)) = 0
      rw [pderiv_C, map_zero]
  · intro f
    rfl

end BMSZ.Theory.LeviExtension.Effective
