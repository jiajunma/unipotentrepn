import CombUnipotent.Analysis.NativeRallisSourceAverage

/-! # Translation bounds and separation for weighted orbit averages -/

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

omit [TopologicalSpace G] [BorelSpace G] in
theorem Average.bound [MeasurableMul G] [dg.IsMulRightInvariant] (h : Average dg w π m p q)
    (hw : ∀ g, 0 < w g) (t : G) (c : ℝ) (hc : 1 ≤ c)
    (ht : ∀ g, w (g*t) ≤ w g * c) (x : E) :
    q (π t x) ≤ c^m * q x := by
  have hc' : 0 < c := one_pos.trans_le hc
  have hcm : 0 < c^m := pow_pos hc' _
  have h₁ : Integrable (fun g ↦ (w (g*t) ^ m)⁻¹ * (p (π (g*t) x))^2) dg :=
    (h.summable x).comp_mul_right t
  have h₂ (g) : (w g ^ m)⁻¹ ≤ c^m * (w (g*t) ^ m)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ (pow_pos (hw g) _) (pow_pos (hw _) _)).mpr
    simpa only [one_mul,mul_one,mul_pow,mul_comm] using pow_le_pow_left₀ (hw (g*t)).le (ht g) m
  apply le_of_sq_le_sq _ (mul_nonneg hcm.le (apply_nonneg _ _))
  rw [mul_pow,h.square,h.square,← integral_mul_right_eq_self
    (fun g ↦ (w g ^ m)⁻¹ * (p (π g x))^2) t,← integral_const_mul]
  refine integral_mono (h.summable _) (h₁.const_mul _) (fun g ↦ ?_)
  change _ ≤ (c^m)^2 * ((w (g*t)^m)⁻¹ * (p (π (g*t) x))^2)
  rw [← mul_assoc,map_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (h₂ g).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (one_le_pow₀ hc) (by decide : (2:ℕ) ≠ 0))
    (inv_nonneg.mpr (pow_nonneg (hw _).le _)))

omit [BorelSpace G] in
theorem Average.detect [dg.IsOpenPosMeasure] [OpensMeasurableSpace G]
    (h : Average dg w π m p q) (W : Decay.Weight dg w)
    (hp : Continuous p) (hs : ∀ x, Continuous fun g ↦ π g x)
    (x : E) (hx : q x = 0) (t : G) : p (π t x) = 0 := by
  by_contra hn
  have e := h.square x
  rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
  refine (ne_of_gt (integral_pos_of_integrable_nonneg_ne_zero (x := t) ?_
    (h.summable x) ?_ ?_)) e.symm
  · exact ((W.continuous.pow m).inv₀ (fun g ↦ (pow_pos (W.pos g) _).ne')).mul
      ((hp.comp (hs x)).pow 2)
  · exact fun g ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg (W.pos _).le _)) (sq_nonneg _)
  exact mul_ne_zero (inv_ne_zero (pow_pos (W.pos _) _).ne') (pow_ne_zero _ hn)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
