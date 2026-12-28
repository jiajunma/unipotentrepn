import CombUnipotent.Theory.WavefrontKFinite

/-! # The Haar density on the compact flag chart -/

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

theorem proportional :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ I, p.Window I →
      (∫⁻ k, I k ∂compactHaar C) = c * p.integral I := by
  obtain ⟨A,ho,hz,hs,ht⟩ := p.finite_test
  have hj : p.Window (probe C P A) :=
    p.window_cutoff ho hs measurable_const (fun _ _ _ ↦ rfl)
  obtain ⟨h₁,h₂⟩ := p.probe_mass ho hz
  have h₃ := p.probe_pos ho hz
  let a := ∫⁻ k, probe C P A k ∂compactHaar C
  let b := p.integral (probe C P A)
  have h₀ : a / b ≠ 0 := (ENNReal.div_pos h₁.ne' ht.ne).ne'
  have h₄ : a / b ≠ ⊤ := (ENNReal.div_lt_top h₂.ne h₃.ne').ne
  refine ⟨(a/b).toNNReal,ENNReal.toNNReal_pos h₀ h₄,?_⟩
  intro I hi
  rw [ENNReal.coe_toNNReal h₄]
  calc
    _ = (∫⁻ k, I k ∂compactHaar C) * b * b⁻¹ := by
      rw [mul_assoc,ENNReal.mul_inv_cancel h₃.ne' ht.ne,mul_one]
    _ = (a/b) * p.integral I := by
      unfold b
      rw [p.compare hi hj, div_eq_mul_inv]
      unfold a
      ac_rfl

theorem measure_law : ∃ c : ℝ≥0, 0 < c ∧ p.MeasureLaw c := by
  obtain ⟨c,hc,e⟩ := p.proportional
  refine ⟨c,hc,?_⟩
  intro I hi hm
  have h := p.window_cutoff p.open_region Set.Subset.rfl hi hm
  have hA : MeasurableSet {k : C.compactGroup | flagOf P k ∈ p.region} :=
    (p.open_region.preimage (compact_flag_continuous C P)).measurableSet
  rw [← lintegral_indicator hA]
  refine (e _ h).trans ?_
  unfold integral
  rw [← lintegral_const_mul (f := fun x ↦ cutoff P p.region I (p.rep x) * p.weight x)
    _ ((h.1.comp p.measurable).mul p.weight_measurable)]
  apply setLIntegral_congr_fun p.open_domain.measurableSet
  intro x hx
  simp only [cutoff,Set.indicator,Set.mem_ofPred_eq,ite_eq_left (p.flag x hx),weight,
    ENNReal.ofReal_mul (NNReal.coe_nonneg c),ENNReal.ofReal_coe_nnreal]
  ac_rfl

include p in
theorem coordinates (hp : Isotropic C P) : ∃ c : ℝ≥0, 0 < c ∧ CompactCoordinates C P c := by
  obtain ⟨c,hc,law⟩ := p.measure_law
  exact ⟨c,hc,CompactCoordinates.of_patch hp (p.of_measure c law) (p.flag 0 p.zero_mem)⟩

end CompactDomain
end BMSZ.Theory.WavefrontRow.Incidence.Germs
