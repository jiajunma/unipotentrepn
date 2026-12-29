import CombUnipotent.Analysis.NativeRallisSourceAverage

/-! # Averaging a controlled seminorm preserves its lower bound -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive MeasureTheory StarExact
open scoped NNReal

variable {G E : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} {w : G → ℝ}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {p q : Seminorm ℂ E}

variable {m : ℕ}

omit [BorelSpace G] in
theorem Average.lower [IsTopologicalGroup G] [dg.IsOpenPosMeasure]
    [OpensMeasurableSpace G] [SecondCountableTopology G]
    (W : Decay.Weight dg w) (t : BMSZ.Howe.Scale.Controlled π)
    (h : Average dg w π m t.p q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, t.p x ≤ c * q x := by
  let f (g : G) := (w g ^ m)⁻¹ * ((t.cost g⁻¹)^2)⁻¹
  have hf (g) : 0 < f g :=
    mul_pos (inv_pos.mpr (pow_pos (W.pos g) _)) (inv_pos.mpr (pow_pos (t.pos _) _))
  have hc : Continuous f :=
    ((W.continuous.pow m).inv₀ (fun g ↦ (pow_pos (W.pos g) _).ne')).mul
      (((t.continuous.comp continuous_inv).pow 2).inv₀ (fun g ↦ (pow_pos (t.pos _) _).ne'))
  have he (x : E) (g : G) : f g * (t.p x)^2 ≤ (w g ^ m)⁻¹ * (t.p (π g x))^2 := by
    have hz := t.bound g⁻¹ (π g x)
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hz
    unfold f
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg (W.pos g).le _))
    apply (inv_mul_le_iff₀ (pow_pos (t.pos _) _)).mpr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) hz _
  by_cases hz : ∀ x, t.p x = 0
  · exact ⟨1,one_pos,fun x ↦ by rw [hz,one_mul]; exact apply_nonneg _ _⟩
  push Not at hz
  obtain ⟨x,hx⟩ := hz
  have hi : Integrable f dg := by
    have hi' : Integrable (fun g ↦ f g * (t.p x)^2) dg :=
      (h.summable x).mono' (hc.mul continuous_const).aestronglyMeasurable
        (.of_forall fun g ↦ (Real.norm_of_nonneg
          (mul_nonneg (hf g).le (sq_nonneg _))).trans_le (he x g))
    have he : (fun g ↦ f g * (t.p x)^2 * ((t.p x)^2)⁻¹) = f := by
      funext g
      rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hx),mul_one]
    rw [← he]
    exact hi'.mul_const _
  have h₀ : 0 < ∫ g, f g ∂dg :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 1) hc hi (fun g ↦ (hf g).le) (hf _).ne'
  have h₁ := Real.sqrt_pos.mpr h₀
  refine ⟨_,inv_pos.mpr h₁,fun y ↦ (le_inv_mul_iff₀ h₁).mpr ?_⟩
  apply le_of_sq_le_sq _ (apply_nonneg _ _)
  rw [mul_pow,Real.sq_sqrt h₀.le,h.square,← integral_mul_const]
  exact integral_mono (hi.mul_const _) (h.summable y) (he y)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
