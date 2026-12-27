import CombUnipotent.Theory.GoodSobolevSkew

/-! # From scalar derivatives on a dense set to strong Hilbert derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

open MeasureTheory

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {j : E → H} {f g : ℝ → H} (hj : DenseRange j) (hg : Continuous g)
  (hd : ∀ x t, HasDerivAt (fun s ↦ ⟪j x,f s⟫_ℂ) ⟪j x,g t⟫_ℂ t)

include hj hg hd

theorem integral (t : ℝ) : (∫ s in (0:ℝ)..t, g s) = f t - f 0 := by
  apply ext_inner_left ℂ
  intro v
  refine hj.induction_on v (p := fun y ↦ ⟪y,∫ s in (0:ℝ)..t, g s⟫_ℂ = ⟪y,f t - f 0⟫_ℂ)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro x
  rw [inner_sub_right]
  change (innerSL ℂ (j x)) _ = _
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
    (hg.intervalIntegrable (μ := volume) 0 t)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd x s)
    (((innerSL ℂ (j x)).continuous.comp hg).intervalIntegrable _ _)

theorem strong (t : ℝ) : HasDerivAt f (g t) t := by
  have he : (fun r ↦ (∫ s in (0:ℝ)..r, g s) + f 0) = f := by
    funext r
    rw [integral hj hg hd,sub_add_cancel]
  have hh := (intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable (μ := volume) 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter
      (hg.continuousAt (x := t))).add_const (f 0)
  rwa [he] at hh

end BMSZ.Theory.GoodSobolev
