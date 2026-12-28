import CombUnipotent.Theory.WavefrontKOverlap

/-! # Comparing the local density and Haar measure by compact averaging -/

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

def integral (I : C.compactGroup → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in p.domain, I (p.rep x) * p.weight x ∂radicalLebesgue C P

def pairing (I J : C.compactGroup → ℝ≥0∞) (k : C.compactGroup) : ℝ≥0∞ :=
  ∫⁻ x in p.domain, I (k * p.rep x) * J (p.rep x) * p.weight x ∂radicalLebesgue C P

theorem pairing_swap (k : C.compactGroup) (hi : p.Window I) (hj : p.Window J) :
    p.pairing I J k = p.pairing J I k⁻¹ := by
  rw [pairing,pairing,p.restrict_overlap k hi,p.restrict_overlap k⁻¹ hj,
    p.move_integral k (fun z ↦ J (k⁻¹ * p.rep z) * I (p.rep z))]
  apply setLIntegral_congr_fun (p.open_overlap k).measurableSet
  intro z hz
  simp only [hj.2.1 _ _ (p.move_back k hz),hi.2.1 _ _ (p.move_mem k hz).2,mul_comm (I _)]

theorem pairing_average (hi : Measurable I) (hj : Measurable J) :
    (∫⁻ k, p.pairing I J k ∂compactHaar C) =
      (∫⁻ k, I k ∂compactHaar C) * p.integral J := by
  have := right C
  have h : Measurable (fun t : C.compactGroup × realRadical C P ↦
      I (t.1 * p.rep t.2) * J (p.rep t.2) * p.weight t.2) :=
    ((hi.comp (measurable_fst.mul (p.measurable.comp measurable_snd))).mul
      (hj.comp (p.measurable.comp measurable_snd))).mul (p.weight_measurable.comp measurable_snd)
  unfold pairing integral
  rw [lintegral_lintegral_swap h.aemeasurable,
    ← lintegral_const_mul (f := fun x ↦ J (p.rep x) * p.weight x) _ ((hj.comp p.measurable).mul p.weight_measurable)]
  apply lintegral_congr
  intro x
  rw [lintegral_mul_const (f := fun g ↦ I (g * p.rep x) * J (p.rep x)) _ ((hi.comp (measurable_id.mul_const _)).mul_const _),
    lintegral_mul_const (f := fun g ↦ I (g * p.rep x)) _ (hi.comp (measurable_id.mul_const _)),lintegral_mul_right_eq_self,
    mul_assoc]

theorem compare (hi : p.Window I) (hj : p.Window J) :
    (∫⁻ k, I k ∂compactHaar C) * p.integral J =
      (∫⁻ k, J k ∂compactHaar C) * p.integral I := by
  have := inv C
  rw [← p.pairing_average hi.1 hj.1,← p.pairing_average hj.1 hi.1,
    ← lintegral_inv_eq_self (p.pairing J I)]
  exact lintegral_congr fun k ↦ p.pairing_swap k hi hj

end CompactDomain
end BMSZ.Theory.WavefrontRow.Incidence.Germs
