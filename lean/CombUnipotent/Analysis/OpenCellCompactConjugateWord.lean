import CombUnipotent.Analysis.OpenCellCompactConjugatePatch

/-! # Adjoint coefficients of matrix product coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixAdjoint
open OneParam
variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (ℝ → K)} {Y : Set (ℝ → H)}
  {u : E → H} {T : H →* (W →L[ℝ] W)} {i : K →* H}

omit [IsTopologicalGroup H] in
theorem smooth_word (hT : Continuous T) (hu : Extension.Product Y u) :
    ContDiff ℝ ∞ (T ∘ u) := by
  induction hu with
  | unit => exact contDiff_const
  | @step v d _ hd _ a ih =>
    simp only [Function.comp_def,map_mul]
    exact ih.mul ((OneParam.smooth T hT hd).comp a.contDiff)

omit [Group K] [IsTopologicalGroup K] [IsTopologicalGroup H] in
theorem product (hu : Extension.Product Y u)
    (g : K → ℝ → E) (hg : ∀ k, ContDiff ℝ 2 (g k))
    (hz : ∀ k, g k 0 = 0) (v : K → E) (hv : Continuous v)
    (hh : ∀ k, HasDerivAt (g k) (v k) 0)
    (hs : ∀ p ∈ P, DifferentiableAt ℝ (v ∘ p) 0) :
    Derivative.Product P Y (fun k t ↦ u (g k t)) := by
  induction hu with
  | unit => exact .one
  | @step w d _ hd hy a ih =>
    refine .mul ih (.axis hy hd (a := fun k ↦ a ∘ g k)
      (fun k ↦ a.contDiff.comp (hg k)) (by simp [hz]) ?_)
    have he (k) : deriv (a ∘ g k) 0 = a (v k) :=
      (a.hasFDerivAt.comp_hasDerivAt 0 (hh k)).deriv
    simp_rw [he]
    refine ⟨Complex.continuous_ofReal.comp (a.continuous.comp hv), fun p h ↦ ?_⟩
    exact Complex.ofRealCLM.differentiableAt.comp _ (a.differentiableAt.comp _ (hs p h))

omit [IsTopologicalGroup H] in
theorem inverse {q : K → ℝ → K} (h : Derivative.Product P P q) :
    Built P (fun k ↦ q k⁻¹) := by
  induction h with
  | one => exact .one
  | axis hp hd ha hz hc =>
    apply Built.axis hp hd (a := fun k ↦ _)
    · exact fun k ↦ ha k⁻¹
    · exact fun k ↦ hz k⁻¹
    · simpa only [Function.comp_def,Complex.ofReal_re]
        using (Complex.continuous_re.comp (hc.1.comp continuous_inv))
  | mul _ _ ih ig => exact .mul ih ig

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
