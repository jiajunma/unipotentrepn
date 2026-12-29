import CombUnipotent.Howe.SobolevJet

/-!
# Continuous translation control on the chosen derivative seminorm

The coordinate adjoint gives the cost of moving derivatives through
a translate. This ensures that the next smoothing error can use
exactly the sum of first derivatives of the preceding seminorm.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Scale Filter Topology

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} (D : Fin n → E →L[ℂ] E) (q : Controlled π)
variable [IsTopologicalGroup G] {B : Type} [NormedRing B] [NormedAlgebra ℝ B]
  (c : Scale.Coordinates G B n)

def distortion (g : G) (i : Fin n) : ℝ :=
  ∑ k, ‖(c.adjoint g⁻¹ (Scale.axis i) k : ℂ)‖

theorem distortion_continuous (i : Fin n) : Continuous fun g ↦ distortion c g i := by
  have h : Continuous fun g ↦ c.adjoint g⁻¹ (Scale.axis i) := by
    change Continuous fun g ↦ c.P (c.T g⁻¹ * c.L (Scale.axis i) * c.T g⁻¹⁻¹)
    exact c.P.continuous.comp
      (((c.cont.comp continuous_inv).mul continuous_const).mul (c.cont.comp continuous_inv.inv))
  exact continuous_finsetSum _ fun k _ ↦ ((continuous_apply k).comp h).ofReal.norm

def jetCost (g : G) : ℝ := q.cost g + ∑ i, q.cost g * distortion c g i

omit [IsTopologicalGroup G] in
theorem jetCost_pos (g : G) : 0 < jetCost q c g := by
  exact add_pos_of_pos_of_nonneg (q.pos g) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (q.pos g).le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

theorem jetCost_continuous : Continuous (jetCost q c) :=
  q.continuous.add (continuous_finsetSum _ fun i _ ↦ q.continuous.mul (distortion_continuous c i))

variable [FiniteDimensional ℝ B] [ContinuousSMul ℂ E] [SeparatingDual ℂ E]
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ i, Generates π (c.d i) (D i))

include hs hd in
theorem translated_axis (g : G) (x : E) (i : Fin n) :
    D i (π g x) = π g (Scale.derived D (c.adjoint g⁻¹ (Scale.axis i)) x) := by
  have e := c.covariance hs hd g⁻¹ (Scale.axis i) (π g x)
  rw [derived_axis,← mul_apply_eq_comp (π g⁻¹) (π g),← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at e
  rw [← e,← mul_apply_eq_comp (π g) (π g⁻¹),← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

include hs hd in
theorem translated_jet (g : G) (x : E) :
    jet D q (π g x) ≤ jetCost q c g * jet D q x := by
  rw [jet_apply,jetCost,add_mul,Finset.sum_mul]
  refine add_le_add ((q.bound g x).trans
    (mul_le_mul_of_nonneg_left (jet_zero D q x) (q.pos g).le)) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [translated_axis D c hs hd,mul_assoc]
  exact (q.bound g _).trans (mul_le_mul_of_nonneg_left (derived_jet D q _ x) (q.pos g).le)

def jetControl (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ i, Generates π (c.d i) (D i)) :
    Controlled π where
  p := jet D q
  cont := jet_continuous D q
  cost := jetCost q c
  pos := jetCost_pos q c
  continuous := jetCost_continuous q c
  bound := translated_jet D q c hs hd

end BMSZ.Howe.Sobolev
