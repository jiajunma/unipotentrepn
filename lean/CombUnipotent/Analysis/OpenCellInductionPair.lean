import CombUnipotent.Analysis.OpenCellInductionPicture
import CombUnipotent.Analysis.MatrixIntegral

/-!
# The compact induced pairing

Joint continuity follows from a uniform seminorm estimate. Left separation
needs only dense evaluation of the second sections and their closure under
multiplication by conjugate scalar coefficients.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory
open scoped ComplexConjugate

variable {A D E U X : Type*} [TopologicalSpace X]
  [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

structure CompactPair (e : X → A →L[ℂ] E) (f : X → D →L[ℂ] U) (B : Pairing E U) : Prop where
  left : Continuous fun z : A × X ↦ e z.2 z.1
  right : Continuous fun z : D × X ↦ f z.2 z.1
  coeff : Continuous fun z : E × U ↦ B z.1 z.2

namespace CompactPair
variable {e : X → A →L[ℂ] E} {f : X → D →L[ℂ] U} {B : Pairing E U} (c : CompactPair e f B)

include c in
theorem continuous (z : A) (w : D) : Continuous fun x ↦ B (e x z) (f x w) :=
  c.coeff.comp ((c.left.comp (continuous_const.prodMk continuous_id)).prodMk
    (c.right.comp (continuous_const.prodMk continuous_id)))

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (ν : Measure X) [IsFiniteMeasure ν]

def form : Pairing A D :=
  integratePair (fun x ↦ ((B.comp (e x).toLinearMap).flip.comp (f x).toLinearMap).flip)
    (dg := ν) fun z w ↦
      (c.continuous z w).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem formula (z : A) (w : D) :
    c.form ν z w = ∫ x, B (e x z) (f x w) ∂ν := rfl

theorem continuous_form [PolynormableSpace ℂ E] [PolynormableSpace ℂ U]
    [IsTopologicalAddGroup A] [IsTopologicalAddGroup D] :
    Continuous fun z : A × D ↦ c.form ν z.1 z.2 := by
  obtain ⟨p,q,hp,hq,h⟩ := Frechet.pairing_seminorms c.coeff
  obtain ⟨r,hr,hr'⟩ := compact_family e c.left hp
  obtain ⟨s,hs,hs'⟩ := compact_family f c.right hq
  apply pairing_continuous _ hr hs (C := ν.real Set.univ)
  intro z w
  rw [c.formula]
  refine (norm_integral_le_of_norm_le (integrable_const (r z * s w))
    (Filter.Eventually.of_forall fun x ↦ (h _ _).trans
      (mul_le_mul (hr' x z) (hs' x w) (apply_nonneg _ _) (apply_nonneg _ _)))).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_assoc]

theorem nondegenerate [ν.IsOpenPosMeasure]
    (detect : ∀ z, (∀ x, e x z = 0) → z = 0) (dense : ∀ x, DenseRange (f x))
    (mult : ∀ z w, ∃ w', ∀ x, f x w' = conj (B (e x z) (f x w)) • f x w)
    (sep : ∀ u, (∀ v, B u v = 0) → u = 0) (z : A)
    (hz : ∀ w, c.form ν z w = 0) : z = 0 := by
  apply detect
  intro y
  apply sep
  intro v
  refine (dense y).induction_on v (isClosed_eq (c.coeff.comp
    (continuous_const.prodMk continuous_id)) continuous_const) ?_
  intro w
  obtain ⟨w',hw'⟩ := mult z w
  let b := fun x ↦ B (e x z) (f x w)
  have he : (∫ x, ‖b x‖ ^ 2 ∂ν) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero,← hz w',c.formula]
    apply integral_congr_ae
    filter_upwards with x
    rw [hw',map_smul,smul_eq_mul,Complex.conj_mul',Complex.ofReal_pow]
  by_contra h
  have hc : Continuous fun x ↦ ‖b x‖ ^ 2 := (c.continuous z w).norm.pow 2
  exact (integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := ν))
    (fun _ ↦ sq_nonneg _) (x := y) (pow_ne_zero 2 (norm_ne_zero_iff.mpr h))).ne' he

end CompactPair
end BMSZ.Analysis.OpenCell.Induction
