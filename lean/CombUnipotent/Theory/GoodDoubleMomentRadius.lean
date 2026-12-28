import CombUnipotent.Theory.GoodDoubleMomentOrders
import CombUnipotent.Theory.GoodAbsoluteScoped

/-! # The two Cartan radii in the actual comparison -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open GoodAbsolute (radius radius_continuous)
variable {S A U : ClassicalGroup} {θ φ : ℝ}

/-- The parameters are charged against the first and second margins,
respectively. In the product measure the intermediate group comes first. -/
def exponent (S A : ClassicalGroup) (θ φ : ℝ) (z : S.G × A.G) : ℝ :=
  S.sig.kind.alpha * θ * radius A z.2 + S.sig.kind.alpha * φ * radius S z.1

theorem continuous_exponent (S A : ClassicalGroup) (θ φ : ℝ) :
    Continuous (exponent S A θ φ) :=
  (continuous_const.mul ((radius_continuous A).comp continuous_snd)).add
    (continuous_const.mul ((radius_continuous S).comp continuous_fst))

theorem adjust (θ φ : ℝ) (z : S.G × A.G) :
    Real.exp (Analysis.joint S.sig.kind.alpha S.sig.kind.beta (S.sig.dim - θ) (A.sig.dim - φ)
      (S.native.coord z.1) (A.native.coord z.2)) =
    Real.exp (exponent S A θ φ z) *
      Real.exp (Analysis.joint S.sig.kind.alpha S.sig.kind.beta S.sig.dim A.sig.dim
        (S.native.coord z.1) (A.native.coord z.2)) := by
  rw [← Real.exp_add]
  congr 1
  unfold exponent Analysis.joint radius Function.comp
  ring

def box (S A : ClassicalGroup) (R T : ℝ) : Set (S.G × A.G) :=
  {z | radius A z.2 < R ∧ radius S z.1 < T}

theorem measurable_box (S A : ClassicalGroup) (R T : ℝ) : MeasurableSet (box S A R T) :=
  (measurableSet_lt ((radius_continuous A).comp continuous_snd).measurable measurable_const).inter
    (measurableSet_lt ((radius_continuous S).comp continuous_fst).measurable measurable_const)

theorem outside (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) {R T : ℝ} (z : S.G × A.G)
    (hz : z ∉ box S A R T) :
    min (S.sig.kind.alpha * θ * R) (S.sig.kind.alpha * φ * T) ≤ exponent S A θ φ z := by
  have ha := mul_nonneg S.sig.kind.alpha_pos.le hθ
  have hs := mul_nonneg S.sig.kind.alpha_pos.le hφ
  by_cases h : radius A z.2 < R
  · have ht := le_of_not_gt (fun l ↦ hz ⟨h,l⟩)
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left ht hs).trans
      (le_add_of_nonneg_left (mul_nonneg ha (mass_nonneg _))))
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (le_of_not_gt h) ha).trans
      (le_add_of_nonneg_right (mul_nonneg hs (mass_nonneg _))))

end BMSZ.Theory.GoodDoubleMoment
