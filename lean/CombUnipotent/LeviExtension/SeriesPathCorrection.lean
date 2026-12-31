import CombUnipotent.LeviExtension.SeriesPathExistence
import CombUnipotent.LeviExtension.SeriesPathSection
import CombUnipotent.LeviExtension.CorrectedPathOrigin
import CombUnipotent.LeviExtension.CorrectedPathProjection

/-! # Correct a formal displacement to the transverse slice using its time-triangular differential -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {U Y α : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℂ Y] [Finite α]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Correct a formal displacement to the transverse slice using its time-triangular differential. -/
theorem series_path_correction
    (p : U →ₗ[ℂ] Y) (w : Y ≃ₗ[ℂ] (α → ℂ))
    (D : MvPowerSeries (Option α) ℂ ⊗[ℂ] U)
    (hD : (origin (Option α) ℂ).toLinearMap.rTensor U D = 0)
    (c : α → ℂ)
    (hs : ∀ u : MvPowerSeries (Option α) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ,
      (∀ a, (u a).fst = origin (Option α) ℂ a) →
      ∀ i, (u (read ((LinearMap.proj i).comp w.toLinearMap)
        (p.lTensor (MvPowerSeries (Option α) ℂ) D))).snd =
        (u (X (some i))).snd + c i * (u (X none)).snd) :
    ∃ r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ,
      r (X none) = X () ∧ (origin Unit ℂ).comp r = origin (Option α) ℂ ∧
      (origin Unit ℂ).toLinearMap.rTensor U (r.toLinearMap.rTensor U D) = 0 ∧
      ∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
        (p.lTensor (MvPowerSeries Unit ℂ) (r.toLinearMap.rTensor U D)) = 0 := by
  let a := origin (Option α) ℂ
  let W : α → MvPowerSeries (Option α) ℂ := fun i =>
    read ((LinearMap.proj i).comp w.toLinearMap)
      (p.lTensor (MvPowerSeries (Option α) ℂ) D)
  have h0 : ∀ i, constantCoeff (W i) = 0 := by
    intro i
    have h := corrected_path_entry a (p.lTensor _ D)
      ((LinearMap.proj i).comp w.toLinearMap) (W i) rfl
    have hDa : a.toLinearMap.rTensor U D = 0 := hD
    simp only [← corrected_path_operator a D p, hDa, map_zero] at h
    change a (W i) = 0
    exact h.symm
  obtain ⟨e, he, hwe⟩ := series_path_existence W h0 c hs
  obtain ⟨r, hr, hwr, ha⟩ := series_path_section W e he hwe
  refine ⟨r, hr, ha, ?_, ?_⟩
  · exact corrected_path_origin r (origin Unit ℂ) D a ha hD
  · intro i
    exact corrected_path_projection r D p ((LinearMap.proj i).comp w.toLinearMap)
      (W i) rfl (hwr i)

end BMSZ.Theory.LeviExtension.Effective
