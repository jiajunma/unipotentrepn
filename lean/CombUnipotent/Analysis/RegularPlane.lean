import CombUnipotent.Analysis.WeakRegular

/-!
# Continuous almost invariant cutoffs from linear volume growth

Only two-sided bounds on the measures of length balls are used. The
normalizing constant is the true integral of the square of the cutoff.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

structure Length (dg : Measure G) where
  l : G → ℝ
  cont : Continuous l
  nonneg : ∀ x, 0 ≤ l x
  osc : ∀ g x, |l (g⁻¹*x) - l x| ≤ l g
  compact : ∀ R : ℝ, IsCompact {x | l x ≤ R}
  c : ℝ
  pos : 0 < c
  bounds : ∀ R : ℝ, 0 < R →
    c*R ≤ dg.real {x | l x ≤ R} ∧ dg.real {x | l x ≤ R} ≤ 2*c*R

namespace Length

variable {dg : Measure G} (L : Length dg) {R : ℝ}

def tent (L : Length dg) (R : ℝ) (x : G) := max 0 (R - L.l x)

theorem continuous (R : ℝ) : Continuous (L.tent R) :=
  continuous_const.max (continuous_const.sub L.cont)

theorem support [T2Space G] (R : ℝ) : HasCompactSupport (L.tent R) := by
  apply HasCompactSupport.intro (L.compact R)
  intro x hx
  exact max_eq_left (sub_nonpos.mpr (le_of_not_ge hx))

theorem change (R : ℝ) (g x : G) : |L.tent R (g⁻¹*x) - L.tent R x| ≤ L.l g := by
  have h := abs_le.mp (L.osc g x)
  have := L.nonneg g
  unfold tent
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

variable [T2Space G] [BorelSpace G] [dg.IsHaarMeasure]

theorem int (R : ℝ) : Integrable (L.tent R) dg :=
  (L.continuous R).integrable_of_hasCompactSupport (L.support R)

theorem int_sq (R : ℝ) : Integrable (fun x ↦ L.tent R x ^ 2) dg :=
  (show Continuous ((fun x : ℝ ↦ x^2) ∘ L.tent R) from
    (continuous_id.pow 2).comp (L.continuous R)).integrable_of_hasCompactSupport
      ((L.support R).comp_left (by simp))

theorem upper (hr : 0 < R) : (∫ x, L.tent R x ∂dg) ≤ R * (2*L.c*R) := by
  let s := {x | L.l x ≤ R}
  have hs : MeasurableSet s := isClosed_le L.cont continuous_const |>.measurableSet
  have hi : Integrable (s.indicator (fun _ ↦ R)) dg :=
    (integrableOn_const (L.compact R).measure_ne_top).integrable_indicator hs
  calc
    _ ≤ ∫ x, s.indicator (fun _ ↦ R) x ∂dg := by
      apply integral_mono (L.int R) hi
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        exact max_le hr.le (sub_le_self _ (L.nonneg _))
      · rw [Set.indicator_of_notMem hx]
        exact max_le le_rfl (sub_nonpos.mpr (le_of_not_ge hx))
    _ = R * dg.real s := by rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (L.bounds R hr).2 hr.le

theorem lower (hr : 0 < R) :
    (R/2)^2 * (L.c*(R/2)) ≤ ∫ x, L.tent R x ^ 2 ∂dg := by
  let s := {x | L.l x ≤ R/2}
  have hs : MeasurableSet s := isClosed_le L.cont continuous_const |>.measurableSet
  have hi : Integrable (s.indicator (fun _ ↦ (R/2)^2)) dg :=
    (integrableOn_const (L.compact (R/2)).measure_ne_top).integrable_indicator hs
  calc
    _ ≤ (R/2)^2 * dg.real s := mul_le_mul_of_nonneg_left
      (L.bounds (R/2) (half_pos hr)).1 (sq_nonneg _)
    _ = ∫ x, s.indicator (fun _ ↦ (R/2)^2) x ∂dg := by
      rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply integral_mono hi (L.int_sq R)
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        change L.l x ≤ R/2 at hx
        exact pow_le_pow_left₀ (half_pos hr).le
          (le_trans (by linarith : R/2 ≤ R - L.l x) (le_max_right _ _)) _
      · rw [Set.indicator_of_notMem hx]
        exact sq_nonneg _

end Length
end BMSZ.Analysis.Positive.RegularPlane
