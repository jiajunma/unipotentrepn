import CombUnipotent.LeviExtension.SeriesPathMap
import CombUnipotent.LeviExtension.SeriesPathInjective
import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # A centered substitution with an invertible tangent map yields the required automorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)

/-- A centered substitution with an invertible tangent map yields the required automorphism. -/
theorem series_path_existence (h0 : ∀ i, constantCoeff (W i) = 0) (c : α → ℂ) (hs : ∀ u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ, (∀ a, (u a).fst = origin (Option α) ℂ a) → ∀ i, (u (W i)).snd = (u (X (some i))).snd + c i * (u (X none)).snd) :
    ∃ e : MvPowerSeries (Option α) ℂ ≃ₐ[ℂ] MvPowerSeries (Option α) ℂ, e (X none) = X none ∧ ∀ i, e (X (some i)) = W i := by
  classical
  obtain ⟨g, ht, hw⟩ := series_path_map (W := W) h0
  have hcenter : (origin (Option α) ℂ).comp g = origin (Option α) ℂ := series_point _
  have hinj : tangent_injective (origin (Option α) ℂ) g :=
    series_path_injective (W := W) (f := g) ht hw c hs
  obtain ⟨e, he⟩ := series_inverse hcenter hinj
  refine ⟨e, ?_, ?_⟩
  · change e.toAlgHom (X none) = X none
    rw [he, ht]
  · intro i
    change e.toAlgHom (X (some i)) = W i
    rw [he, hw]

end BMSZ.Theory.LeviExtension.Effective
