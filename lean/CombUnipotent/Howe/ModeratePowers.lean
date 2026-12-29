import CombUnipotent.Howe.ModeratePropagation
import CombUnipotent.Analysis.NativeRallisSourcePolynomial

/-!
# A finite list of central powers

A monic relation bounds the next power of the central operator.
If the polynomial has degree zero, multiply by the indeterminate
so the list still contains the identity operator.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Polynomial Finset

variable {E : Type} [AddCommGroup E] [Module ℂ E] {p : Seminorm ℂ E} {T : Module.End ℂ E}

theorem positive_degree (h : ∃ r : ℂ[X], r.Monic ∧ aeval T r = 0) :
    ∃ r : ℂ[X], 0 < r.natDegree ∧ r.Monic ∧ aeval T r = 0 := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r * X,by simp [natDegree_mul hr.ne_zero X_ne_zero],hr.mul monic_X,
    by rw [map_mul,he,zero_mul]⟩

variable {Z : Type} {l : Filter Z} {x y : Z → E}

theorem next_power {r : ℂ[X]} (hr : r.Monic) (he : aeval T r = 0)
    (h : ∀ i < r.natDegree, Limited p l (fun z ↦ (T^i) (x z))) :
    Limited p l (fun z ↦ (T^r.natDegree) (x z)) := by
  choose! C hc hb using h
  let M := ∑ i ∈ range r.natDegree, C i
  have hn (i) (hi : i ∈ range r.natDegree) : 0 ≤ C i := hc i (mem_range.mp hi)
  refine ⟨(∑ i ∈ range r.natDegree, ‖r.coeff i‖) * M,
    mul_nonneg (sum_nonneg (fun _ _ ↦ norm_nonneg _)) (sum_nonneg hn),?_⟩
  have ht : ∀ᶠ z in l, ∀ i ∈ range r.natDegree, p ((T^i) (x z)) ≤ C i :=
    (eventually_all_finset _).mpr fun i hi ↦ hb i (mem_range.mp hi)
  filter_upwards [ht] with z hz
  exact RallisRange.SourceNorms.top_power hr he p (x z) M fun i hi ↦
    (hz i (mem_range.mpr hi)).trans (single_le_sum hn (mem_range.mpr hi))

end BMSZ.Howe.Moderate
