import CombUnipotent.Analysis.OpenCellCompactHaarBasis

/-! # Fubini over the coordinate cube including dimension zero -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open scoped Pointwise
open ContinuousLinearMap
variable {K W E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* (W →L[ℝ] W)} {n : ℕ}


def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

theorem integral_cube (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x in cube (n+1), f x) =
      ∫ t in (0:ℝ)..1, ∫ y in cube n, f (Fin.cons t y) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm
  have h : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).symm
  have he (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hc : Continuous e := by
    simp_rw [show (e : ℝ × (Fin n → ℝ) → (Fin (n+1) → ℝ)) = _ from funext he]
    apply continuous_pi
    rw [Fin.forall_fin_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact ⟨continuous_fst, fun i ↦ (continuous_apply i).comp continuous_snd⟩
  have hs : e ⁻¹' cube (n+1) = Set.Icc (0:ℝ) 1 ×ˢ cube n := by
    ext p
    simp only [cube,Set.mem_preimage,he,Set.mem_prod,Set.mem_Icc,Pi.le_def,
      Fin.forall_fin_succ,Pi.zero_apply,Pi.one_apply,Fin.cons_zero,Fin.cons_succ]
    tauto
  rw [← h.setIntegral_preimage_emb e.measurableEmbedding,hs,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    Measure.volume_eq_prod,← Measure.prod_restrict]
  have hi : Integrable (fun x ↦ f (e x))
      ((volume.restrict (Set.Icc (0:ℝ) 1)).prod (volume.restrict (cube n))) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (hf.comp hc).continuousOn
  rw [integral_prod _ hi]
  simp only [he]

theorem integral_empty (c : ℝ) : (∫ _ in cube 0, c) = c := by
  have he : cube 0 = Set.univ := by
    ext x
    simp [cube]
  rw [setIntegral_const,he,Measure.real,volume_pi,Measure.pi_univ]
  simp

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
