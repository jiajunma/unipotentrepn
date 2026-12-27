import CombUnipotent.Analysis.QuotientDualRank

/-! # Fréchet integration of compact averages and rapidly decaying kernels -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory OpenCell.Frechet

variable {H U : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [SecondCountableTopology H] {dg : Measure H} [SigmaFinite dg]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [FirstCountableTopology U] [CompleteSpace U]
  {σ : H → U →L[ℂ] U} {r : H → ℝ}

/-- The integrability consequence of rapid decrease. -/
def Rapid (dg : Measure H) (r : H → ℝ) : Set (H → ℂ) :=
  {f | Continuous f ∧ ∀ n : ℕ, Integrable (fun g ↦ ‖f g‖ * r g ^ n) dg}

/-- Only a pointwise-in-vector consequence of moderate growth is needed. -/
def Moderate {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    (r : H → ℝ) (σ : H → U →L[ℂ] U) : Prop :=
  ∀ u (p : Seminorm ℂ U), Continuous p → ∃ (n : ℕ) (C : ℝ), ∀ g, p (σ g u) ≤ C * r g ^ n

omit [CompleteSpace U] [SigmaFinite dg] in
theorem rapid_summable (hs : ∀ u, Continuous fun g ↦ σ g u)
    (hm : Moderate r σ) {f} (hf : f ∈ Rapid dg r) (u : U) :
    SummableIn dg (fun g ↦ f g • σ g u) := by
  let : (uniformity U).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace U := UniformSpace.pseudoMetricSpace U
  refine SummableIn.of_bound ((hf.1.smul (hs u)).stronglyMeasurable) ?_
  intro p hp
  obtain ⟨n,C,hc⟩ := hm u p hp
  refine ⟨_,(hf.2 n).const_mul C,fun g ↦ ?_⟩
  rw [map_smul_eq_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc g) (norm_nonneg _)

theorem accepts_rapid (hs : ∀ u, Continuous fun g ↦ σ g u)
    (hm : Moderate r σ) : Accepts dg id σ (Rapid dg r) := by
  intro f hf u
  have h := rapid_summable hs hm hf u
  refine ⟨h.integral,fun L ↦ ?_⟩
  simpa only [id_eq,map_smul,smul_eq_mul] using (h.represents L).2

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] [SecondCountableTopology K] {dk : Measure K}
  [IsFiniteMeasure dk] {i : K → H}

omit [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [SecondCountableTopology H] [SigmaFinite dg] in
theorem accepts_compact (hc : ∀ u, Continuous fun k ↦ σ (i k) u) :
    Accepts dk i σ {f | Continuous f} := by
  let : (uniformity U).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace U := UniformSpace.pseudoMetricSpace U
  intro f hf u
  have h : SummableIn dk (fun k ↦ f k • σ (i k) u) := SummableIn.of_compact (μ := dk)
    ((show Continuous f from hf).smul (hc u)) (HasCompactSupport.of_compactSpace _)
  refine ⟨h.integral,fun L ↦ ?_⟩
  simpa only [map_smul,smul_eq_mul] using (h.represents L).2

end BMSZ.Analysis.QuotientDual
