import CombUnipotent.LeviExtension.SeriesPathEntry
import CombUnipotent.LeviExtension.SeriesPathTime
import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # Tangent injectivity follows from second components on the series generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)

/-- Tangent injectivity follows from second components on the series generators. -/
theorem series_path_injective
    (ht : f (X none) = X none)
    (hw : ∀ i, f (X (some i)) = W i)
    (c : α → ℂ)
    (hs : ∀ u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ,
      (∀ a, (u a).fst = origin (Option α) ℂ a) →
      ∀ i, (u (W i)).snd = (u (X (some i))).snd + c i * (u (X none)).snd) :
    tangent_injective (origin (Option α) ℂ) f := by
  unfold tangent_injective
  intro u v hu hv hcomp
  have htime : (u (X none)).snd = (v (X none)).snd := by
    have h := congrArg
      (fun g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ =>
        g (X none)) hcomp
    have h' : u (X none) = v (X none) := by
      simpa only [AlgHom.comp_apply, ht] using h
    exact congrArg (fun z : TrivSqZeroExt ℂ ℂ => z.snd) h'
  apply series_tangent hu hv
  intro i
  cases i with
  | none => exact htime
  | some j =>
      have h := congrArg
        (fun g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ =>
          g (X (some j))) hcomp
      have hW' : u (W j) = v (W j) := by
        simpa only [AlgHom.comp_apply, hw j] using h
      have hW : (u (W j)).snd = (v (W j)).snd :=
        congrArg (fun z : TrivSqZeroExt ℂ ℂ => z.snd) hW'
      have hsu := hs u hu j
      have hsv := hs v hv j
      have hsum :
          (u (X (some j))).snd + c j * (u (X none)).snd =
            (v (X (some j))).snd + c j * (u (X none)).snd := by
        calc
          (u (X (some j))).snd + c j * (u (X none)).snd =
              (u (W j)).snd := hsu.symm
          _ = (v (W j)).snd := hW
          _ = (v (X (some j))).snd + c j * (v (X none)).snd := hsv
          _ = (v (X (some j))).snd + c j * (u (X none)).snd := by
            rw [← htime]
      exact add_right_cancel hsum

end BMSZ.Theory.LeviExtension.Effective
