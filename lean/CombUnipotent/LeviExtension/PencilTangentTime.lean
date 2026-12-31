import CombUnipotent.LeviExtension.PencilTangentMap
import CombUnipotent.LeviExtension.CayleyPathZero
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! # Choose the pencil tangent homomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

/-- Choose the pencil tangent homomorphism. -/
theorem pencil_tangent_time : ∃ u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ, (∀ f, (u f).fst = origin Unit ℂ f) ∧ (u (MvPowerSeries.X ())).snd = 1 := by
  obtain ⟨u, hu⟩ := pencil_tangent_map
  refine ⟨u, ?_, ?_⟩
  · intro f
    rw [hu f]
    rfl
  · rw [hu (MvPowerSeries.X ())]
    change origin Unit ℂ (pderiv () (MvPowerSeries.X ())) = 1
    rw [pderiv_X_self, map_one]

end BMSZ.Theory.LeviExtension.Effective
