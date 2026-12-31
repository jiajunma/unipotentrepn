import CombUnipotent.LeviExtension.SeriesPathTime
import CombUnipotent.Orbit.Eigenflag.SeriesPoint
import CombUnipotent.Orbit.Eigenflag.SeriesTangent
import CombUnipotent.Orbit.Eigenflag.SeriesCoordinates
import CombUnipotent.Orbit.Eigenflag.OrbitAxes

/-! # The second components agree on each X (some i) -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {α : Type} [Finite α]
    (W : α → MvPowerSeries (Option α) ℂ)
    (f : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries (Option α) ℂ)

/-- The second components agree on each X (some i). -/
theorem series_path_entry
    (ht : f (X none) = X none)
    (hw : ∀ i, f (X (some i)) = W i)
    (c : α → ℂ)
    (hs : ∀ u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ,
      (∀ a, (u a).fst = origin (Option α) ℂ a) →
        ∀ i, (u (W i)).snd = (u (X (some i))).snd + c i * (u (X none)).snd)
    (u v : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (hu : ∀ a, (u a).fst = origin (Option α) ℂ a)
    (hv : ∀ a, (v a).fst = origin (Option α) ℂ a)
    (he : u.comp f = v.comp f) :
    ∀ i, (u (X (some i))).snd = (v (X (some i))).snd := by
  have hnone : (u (X none)).snd = (v (X none)).snd := by
    have h := congrArg (fun g => g (X none)) he
    change u (f (X none)) = v (f (X none)) at h
    rw [ht] at h
    exact congrArg (fun z => z.snd) h
  intro i
  have hWi : u (W i) = v (W i) := by
    have h := congrArg (fun g => g (X (some i))) he
    change u (f (X (some i))) = v (f (X (some i))) at h
    rw [hw i] at h
    exact h
  have hW : (u (W i)).snd = (v (W i)).snd := congrArg (fun z => z.snd) hWi
  have hu' := hs u hu i
  have hv' := hs v hv i
  have hsum :
      (u (X (some i))).snd + c i * (u (X none)).snd =
        (v (X (some i))).snd + c i * (v (X none)).snd := by
    rw [← hu', ← hv']
    exact hW
  rw [hnone] at hsum
  exact add_right_cancel hsum

end BMSZ.Theory.LeviExtension.Effective
