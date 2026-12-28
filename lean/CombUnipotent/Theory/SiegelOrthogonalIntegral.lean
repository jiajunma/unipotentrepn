import CombUnipotent.Theory.SiegelTableauHighest

/-! # A positive Haar pairing on a compact group -/

noncomputable section

namespace BMSZ.Theory.SiegelOrthogonal
open scoped Classical ComplexConjugate
open Module MeasureTheory SiegelRegular

variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {U V W : Submodule ℂ (G → ℂ)} {f g h : G → ℂ}
  (μ : Measure G) [IsFiniteMeasure μ]

def pair (f g : G → ℂ) := ∫ Y, conj (f Y) * g Y ∂μ

theorem integrable (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun Y ↦ conj (f Y) * g Y) μ :=
  ((continuous_star.comp hf).mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem add (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    pair μ f (g+h) = pair μ f g + pair μ f h := by
  simp only [pair,Pi.add_apply,mul_add]
  exact integral_add (integrable μ hf hg) (integrable μ hf hh)

omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsFiniteMeasure μ] in
theorem smul (c : ℂ) (f g : G → ℂ) : pair μ f (c • g) = c * pair μ f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul]

omit [TopologicalSpace G] [CompactSpace G] [BorelSpace G] [IsFiniteMeasure μ] in
theorem swap (f g : G → ℂ) : pair μ g f = conj (pair μ f g) := by
  simp only [pair,← integral_conj,map_mul,starRingEnd_self_apply,mul_comm]

theorem positive [μ.IsOpenPosMeasure] (hf : Continuous f) (hn : f ≠ 0) :
    pair μ f f ≠ 0 := by
  obtain ⟨Y,hy⟩ := Function.ne_iff.mp hn
  change f Y ≠ 0 at hy
  have hd : Continuous (fun X ↦ ‖f X‖ ^ 2) := hf.norm.pow 2
  have hp : 0 < ∫ X, ‖f X‖ ^ 2 ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hd
      (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have he (X) : conj (f X) * f X = ((‖f X‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [pair,he,integral_complex_ofReal,ne_eq,Complex.ofReal_eq_zero]
  exact hp.ne'

omit [CompactSpace G] [IsFiniteMeasure μ] in
theorem translate [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] (f g : G → ℂ) (k : G) :
    pair μ f (left k g) = pair μ (left k⁻¹ f) g := by
  rw [pair,pair,← integral_mul_left_eq_self (μ := μ) (fun X ↦ conj (left k⁻¹ f X) * g X) k]
  simp only [left_apply,inv_mul_cancel_left]

end BMSZ.Theory.SiegelOrthogonal
