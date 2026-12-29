import CombUnipotent.Analysis.NativeRallisSourceSlope
import CombUnipotent.Analysis.NativeRallisSourceCasimir

/-! # Diagonal estimates from the translation cost -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)
  {p : Seminorm ℂ E} {J : Form E}

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem form_continuous (hj : ∀ x, J x x = ↑((p x)^2)) (hc : Continuous p)
    (x : E) : Continuous (J x) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun y ↦ p x * p y) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero,mul_zero] using (hc.tendsto 0).const_mul (p x)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (HasForm.bounded hj x) h

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem diagonal_bound (hj : ∀ x, J x x = ↑((p x)^2)) (hc : Continuous p)
    (hg : LocalGrowth d π p) (X : real A.space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |(J x (infinitesimal d w X x)).re| ≤ C * (p x)^2 := by
  let Y := toTangent A X
  obtain ⟨C,hC,hb⟩ := hg Y
  refine ⟨C,hC,fun x ↦ ?_⟩
  let L : E →L[ℂ] ℂ := ⟨J x,form_continuous hj hc x⟩
  apply derivative_estimate (WeakAction.operator_test d w Y x L)
  filter_upwards [hb] with t ht
  change (J x (π (motion d Y t) x)).re ≤ (J x (π (motion d Y 0) x)).re + _
  rw [(direction d Y).zero,map_one,one_apply_eq_self,hj,Complex.ofReal_re]
  apply (Complex.re_le_norm _).trans
  apply (HasForm.bounded hj x _).trans
  apply (mul_le_mul_of_nonneg_left (ht x) (apply_nonneg _ _)).trans
  exact le_of_eq (by ring)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
