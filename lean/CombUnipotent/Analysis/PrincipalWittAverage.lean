import CombUnipotent.Analysis.PrincipalWittRay

/-!
# Reduction of a single distinguished quadratic coordinate
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Polar
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal

variable {d : ℕ}

def stretch (s : ℝ) (z : Coord d) := √(s^2 + sqLen z)

def multiplier (a s : ℝ) := ENNReal.ofReal (1+a*s^2)

theorem stretch_cont : Continuous (fun p : ℝ × Coord d ↦ stretch p.1 p.2) := by
  unfold stretch sqLen
  fun_prop

theorem multiplier_meas (a : ℝ) : Measurable (multiplier a) := by unfold multiplier; fun_prop

theorem coordinate (i : Fin (d+1)) (x : Coord (d+1)) :
    stretch (x i) (fun j ↦ x (i.succAbove j)) = len x := by
  unfold stretch len sqLen
  rw [i.sum_univ_succAbove (fun j ↦ x j ^ 2)]

theorem split (i : Fin (d+1)) (a : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Coord (d+1), multiplier a (x i) * F (len x)) =
      ∫⁻ s : ℝ, ∫⁻ z : Coord d, multiplier a s * F (stretch s z) := by
  let g := fun p : ℝ × Coord d ↦ multiplier a p.1 * F (stretch p.1 p.2)
  have hg : Measurable g :=
    ((multiplier_meas a).comp measurable_fst).mul (hF.comp stretch_cont.measurable)
  let m := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) ↦ ℝ) i
  have hm : MeasurePreserving m := volume_preserving_piFinSuccAbove _ _
  refine Eq.trans ?_ ((hm.lintegral_comp hg).trans (lintegral_prod g hg.aemeasurable))
  apply lintegral_congr
  intro x
  change _ = multiplier a (x i) * F (stretch (x i) (fun j ↦ x (i.succAbove j)))
  rw [coordinate]

theorem sum_weight {a : ℝ} (ha : 0 ≤ a) (x : Coord (d+1)) :
    (∑ i, multiplier a (x i)) =
      (↑(d+1) : ℝ≥0∞) * multiplier (a/(d+1)) (len x) := by
  unfold multiplier
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,len_sq]
  change ENNReal.ofReal (↑(d+1) + a*sqLen x) = _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  field_simp

theorem average (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s : ℝ, ∫⁻ z : Coord d, multiplier a s * F (stretch s z)) =
      ∫⁻ x : Coord (d+1), multiplier (a/(d+1)) (len x) * F (len x) := by
  let g (i : Fin (d+1)) (x : Coord (d+1)) := multiplier a (x i) * F (len x)
  have hg (i) (_ : i ∈ Finset.univ) : Measurable (g i) :=
    ((multiplier_meas a).comp (measurable_pi_apply i)).mul (hF.comp len_cont.measurable)
  have h := lintegral_finsetSum Finset.univ hg (μ := volume)
  simp only [g,← Finset.sum_mul,sum_weight ha,mul_assoc,split _ _ _ hF,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [lintegral_const_mul _ (by
    exact ((multiplier_meas _).comp len_cont.measurable).mul (hF.comp len_cont.measurable))] at h
  exact (ENNReal.mul_right_inj (by simp) (by simp)).mp h.symm

end BMSZ.Analysis.Principal.Model.Polar
