import CombUnipotent.Analysis.PrincipalWittDensity
import CombUnipotent.Analysis.PrincipalWittVector

/-! # Haar density of AN in the actual quaternionic root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open MeasureTheory MeasureTheory.Measure Real Set Polar
open scoped ENNReal

def flatten : Quat ≃L[ℝ] Coord 4 :=
  QMat.pack.symm.trans ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv)

theorem flatten_apply (x : Quat) : flatten x = ![x.1.re,x.1.im,x.2.re,x.2.im] := rfl

theorem flatten_sq (x : Quat) : sqLen (flatten x) = size x := by
  simp [flatten_apply,sqLen,Fin.sum_univ_succ,size,QMat.norm_formula]
  ring

def horizontalFactor : ℝ :=
  ↑(addHaarScalarFactor (Roots.horizontal.map flatten) (volume : Measure (Coord 4)))

theorem horizontal_pos : 0 < horizontalFactor :=
  NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)

def rangeAN (p : RootSpace) : ℝ := sourceDistance p.1.1 (flatten p.1.2) p.2

theorem range_cont : Continuous rangeAN := by
  have h : Continuous (fun p : RootSpace ↦ ((p.1.1,flatten p.1.2),p.2)) := by fun_prop
  have hh := sourceDistance_cont.comp h
  simp only [Function.comp_def] at hh
  exact hh

theorem horizontal_lin (G : Coord 4 → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, G (flatten x) ∂Roots.horizontal) =
      ENNReal.ofReal horizontalFactor * ∫⁻ x, G x := by
  rw [← lintegral_map hG flatten.continuous.measurable,
    isAddLeftInvariant_eq_smul (Roots.horizontal.map flatten) (volume : Measure (Coord 4)),
    lintegral_smul_measure,horizontalFactor,ENNReal.ofReal_coe_nnreal,ENNReal.smul_def,smul_eq_mul]

theorem range_push (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (rangeAN p) ∂Roots.rootMeasure) =
      ENNReal.ofReal (horizontalFactor * sourceFactor) *
        ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (sinh t^4*sinh (2*t)) * F t := by
  have hm : Measurable (fun p : RootSpace ↦ F (rangeAN p)) := hF.comp range_cont.measurable
  have hs (t : ℝ) :
      (∫⁻ x : Quat, ∫⁻ z : ℝ, F (rangeAN ((t,x),z)) ∂volume ∂Roots.horizontal) =
      ENNReal.ofReal horizontalFactor *
        (∫⁻ x : Coord 4, ∫⁻ z, F (sourceDistance t x z)) := by
    have h : Continuous (fun p : Coord 4 × ℝ ↦ ((t,p.1),p.2)) := by fun_prop
    have h' : Measurable (fun p : Coord 4 × ℝ ↦ F (sourceDistance t p.1 p.2)) :=
      by
        have hh := sourceDistance_cont.comp h
        simp only [Function.comp_def] at hh
        exact hF.comp hh.measurable
    exact horizontal_lin _ h'.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  simp_rw [hs]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,source_formula F hF,
    ENNReal.ofReal_mul horizontal_pos.le,mul_assoc]

end BMSZ.Analysis.Principal.Model.Witt
