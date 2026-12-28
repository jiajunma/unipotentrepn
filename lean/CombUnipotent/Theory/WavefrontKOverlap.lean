import CombUnipotent.Analysis.IntegralTenSchur
import CombUnipotent.Theory.WavefrontKMoveJacobian

/-! # The local flag density is invariant under a change of representative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

namespace CompactDomain
variable (p : CompactDomain C P) {I J : C.compactGroup → ℝ≥0∞}

def weight (x : realRadical C P) := ENNReal.ofReal (p.velocity x).jacobian

theorem weight_measurable : Measurable p.weight :=
  p.measurable_jacobian.ennreal_ofReal

theorem move_integral (k : C.compactGroup) (f : realRadical C P → ℝ≥0∞) :
    (∫⁻ z in p.overlap k⁻¹, f z * p.weight z ∂radicalLebesgue C P) =
      ∫⁻ x in p.overlap k, f (p.move k x) * p.weight x ∂radicalLebesgue C P := by
  have h := p.move_bij k
  rw [← h.image_eq,lintegral_image_eq_lintegral_abs_det_fderiv_mul _
    (p.open_overlap k).measurableSet
    (fun x hx ↦ (p.move_diff k hx).hasFDerivAt.hasFDerivWithinAt) h.injOn]
  apply setLIntegral_congr_fun (p.open_overlap k).measurableSet
  intro x hx
  have e := congrArg ENNReal.ofReal (p.move_jacobian k hx)
  rw [ENNReal.ofReal_mul (p.velocity _).jacobian_pos.le] at e
  simp only [weight,← e]
  ac_rfl

def Window (F : C.compactGroup → ℝ≥0∞) : Prop :=
  Measurable F ∧ (∀ k l, flagOf P k = flagOf P l → F k = F l) ∧
    ∀ k, flagOf P k ∉ p.region → F k = 0

theorem restrict_overlap (k : C.compactGroup) (hi : p.Window I) (J : C.compactGroup → ℝ≥0∞) :
    (∫⁻ x in p.domain, I (k * p.rep x) * J (p.rep x) * p.weight x ∂radicalLebesgue C P) =
      ∫⁻ x in p.overlap k, I (k * p.rep x) * J (p.rep x) * p.weight x ∂radicalLebesgue C P := by
  rw [← lintegral_indicator p.open_domain.measurableSet,
    ← lintegral_indicator (p.open_overlap k).measurableSet]
  apply lintegral_congr
  intro x
  by_cases e : flagOf P (k * p.rep x) ∈ p.region
  · simp [Set.indicator,overlap,e]
  simp [hi.2.2 _ e,overlap,Set.indicator,e]

theorem right (C : ClassicalSpace V) : (compactHaar C).IsMulRightInvariant :=
  Analysis.SectionTen.InductionStep.compact_right _

theorem inv (C : ClassicalSpace V) : (compactHaar C).IsInvInvariant := by
  have := right C
  exact Analysis.Positive.ClassicalRoots.inversion _

end CompactDomain

end BMSZ.Theory.WavefrontRow.Incidence.Germs
