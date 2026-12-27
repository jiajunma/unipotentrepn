import CombUnipotent.Analysis.OpenCellCompactOneParamTheorem
import CombUnipotent.Analysis.IntegralTenRealForms

/-! # Removing the positive normalization of compact Haar measure in Theorem 7.5 -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory QuotientDual
open scoped NNReal

variable {K H U V : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {dk : Measure K} {i : K → H}
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V} {Q : Pairing U V}

omit [Group K] [TopologicalSpace K] in
private theorem divide {c : ℝ≥0} (hc : 0 < c) (f : K → ℂ) :
    ((c : ℝ) : ℂ)⁻¹ • (∫ k, f k ∂c • dk) = ∫ k, f k ∂dk := by
  rw [integral_smul_nnreal_measure,NNReal.smul_def,← Complex.coe_smul]
  exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc.ne')) _

theorem CompactSource.unscale {c : ℝ≥0} (hc : 0 < c) (h : CompactSource (c • dk) i π σ Q) :
    CompactSource dk i π σ Q where
  paired := h.paired
  strong := h.strong
  one := h.one
  inverse := h.inverse
  weak κ hκ y := by
    obtain ⟨z,hz⟩ := h.weak κ hκ y
    exact ⟨((c : ℝ) : ℂ)⁻¹ • z,fun L ↦ by rw [map_smul,hz]; exact divide hc _⟩
  finite κ hκ hf := by
    obtain ⟨S,hS,f⟩ := h.finite κ hκ hf
    refine ⟨S,hS,fun x ↦ ?_⟩
    obtain ⟨y,hy,h⟩ := f x
    exact ⟨_,S.smul_mem ((c : ℝ) : ℂ)⁻¹ hy,fun L ↦ by rw [map_smul,h]; exact divide hc _⟩

end BMSZ.Analysis.StarExact
