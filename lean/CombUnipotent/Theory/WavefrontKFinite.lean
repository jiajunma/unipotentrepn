import CombUnipotent.Theory.WavefrontKProbe

/-! # Finite mass of a small neighborhood in the flag chart -/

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

theorem finite_test :
    ∃ A : Set (Submodule ℂ V), IsOpen A ∧ flagOf P (p.rep 0) ∈ A ∧ A ⊆ p.region ∧
      p.integral (probe C P A) < ⊤ := by
  let b := (p.velocity 0).jacobian + 1
  have h := p.continuous_jacobian.continuousAt (p.open_domain.mem_nhds p.zero_mem)
  have h₀ : (p.velocity 0).jacobian < b := lt_add_one _
  have hb : {z | (p.velocity z).jacobian < b} ∈ 𝓝 (0 : realRadical C P) := h (gt_mem_nhds h₀)
  obtain ⟨B,hB,hb'⟩ := p.parameter 0 p.zero_mem _
    (inter_mem hb (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨A,ha,ho,hz⟩ := mem_nhds_iff.mp
    (inter_mem hB (p.open_region.mem_nhds (p.flag _ p.zero_mem)))
  refine ⟨A,ho,hz,fun _ v ↦ (ha v).2,?_⟩
  let S := Metric.ball (0 : realRadical C P) 1
  have hm : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have ht : radicalLebesgue C P S ≠ ⊤ := measure_ball_lt_top.ne
  let F := S.indicator (fun _ ↦ ENNReal.ofReal b)
  calc
    _ ≤ ∫⁻ z in p.domain, F z ∂radicalLebesgue C P := by
      apply setLIntegral_mono' p.open_domain.measurableSet
      intro z hD
      by_cases ht : flagOf P (p.rep z) ∈ A
      · have hs := hb' z hD (ha ht).1
        have h₁ : z ∈ S := hs.2
        have h₂ : (p.velocity z).jacobian ≤ b := le_of_lt hs.1
        simpa only [probe,cutoff,weight,F,Set.indicator,Set.mem_ofPred_eq,ite_eq_left ht,
          ite_eq_left h₁,one_mul] using ENNReal.ofReal_le_ofReal h₂
      · simp [probe,cutoff,Set.indicator,ht]
    _ ≤ ∫⁻ z, F z ∂radicalLebesgue C P := setLIntegral_le_lintegral _ _
    _ < ⊤ := by
      unfold F
      rw [lintegral_indicator hm,setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht.lt_top

end CompactDomain
end BMSZ.Theory.WavefrontRow.Incidence.Germs
