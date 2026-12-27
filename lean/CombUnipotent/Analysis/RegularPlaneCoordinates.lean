import CombUnipotent.Analysis.RegularPlaneSplit
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pushing an arbitrary left Haar measure to a signed axial coordinate

A continuous proper real coordinate with left translations by all real
numbers has Lebesgue pushforward up to a positive scalar. This does not
use a prescribed Cartan density or any Haar normalization.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Axis (G : Type*) [Group G] [TopologicalSpace G] where
  t : G → ℝ
  cont : Continuous t
  proper : ∀ K : Set ℝ, IsCompact K → IsCompact (t ⁻¹' K)
  shift : ∀ r : ℝ, ∃ g : G, ∀ x, t (g*x) = r + t x
  dist : ∀ g x, |t (g⁻¹*x)| = |t x - t g|

namespace Axis
variable (A : Axis G)

theorem surj : Function.Surjective A.t := by
  intro r
  obtain ⟨g,hg⟩ := A.shift (r - A.t 1)
  exact ⟨g*1,by rw [hg,sub_add_cancel]⟩

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]

theorem haar : (dg.map A.t).IsAddHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply A.cont.measurable hK.measurableSet]
    exact (A.proper K hK).measure_lt_top
  map_add_left_eq_self r := by
    obtain ⟨g,hg⟩ := A.shift r
    rw [Measure.map_map (show Measurable (r + ·) by fun_prop) A.cont.measurable,
      show (r + ·) ∘ A.t = A.t ∘ (g * ·) from funext fun x ↦ (hg x).symm,
      ← Measure.map_map A.cont.measurable (show Measurable (g * ·) by fun_prop),
      map_mul_left_eq_self]
  open_pos U hu hne := by
    rw [Measure.map_apply A.cont.measurable hu.measurableSet]
    exact (hu.preimage A.cont).measure_pos dg (hne.preimage A.surj) |>.ne'

theorem volume :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → dg.real {x | |A.t x| ≤ R} = 2*c*R := by
  have : (dg.map A.t).IsAddHaarMeasure := A.haar dg
  obtain ⟨c,hc,h⟩ : ∃ c : ℝ≥0, 0 < c ∧ dg.map A.t = c • (MeasureTheory.volume : Measure ℝ) :=
    ⟨_,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,by exact_mod_cast hc,fun R hR ↦ ?_⟩
  have he : {x | |A.t x| ≤ R} = A.t ⁻¹' Set.Icc (-R) R := by ext; simp [abs_le]
  rw [he,Measure.real,← Measure.map_apply A.cont.measurable measurableSet_Icc,h,
    smul_apply,Real.volume_Icc]
  change ((c : ℝ≥0∞) * ENNReal.ofReal (R - -R)).toReal = _
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
  ring

def toLength (A : Axis G) : Length dg :=
  let h := A.volume dg
  { l := fun x ↦ |A.t x|
    cont := A.cont.abs
    nonneg := fun _ ↦ abs_nonneg _
    osc := by
      intro g x
      rw [A.dist]
      simpa only [sub_sub_cancel_left,abs_neg] using
        abs_abs_sub_abs_le_abs_sub (A.t x - A.t g) (A.t x)
    compact := by
      intro R
      rw [show {x | |A.t x| ≤ R} = A.t ⁻¹' Set.Icc (-R) R by ext; simp [abs_le]]
      exact A.proper _ isCompact_Icc
    c := h.choose
    pos := h.choose_spec.1
    bounds := by
      intro R hR
      rw [h.choose_spec.2 R hR]
      exact ⟨by nlinarith [h.choose_spec.1],le_rfl⟩ }

include A in
theorem weak [T2Space G] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {τ : Action G Q} (hτ : ∀ v, Continuous (fun g ↦ τ g v)) : WeakRegular dg τ :=
  Length.weak τ (A.toLength dg) hτ

end Axis
end BMSZ.Analysis.Positive.RegularPlane
