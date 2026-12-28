import CombUnipotent.Theory.WavefrontBranchBumps

/-! # From positive smooth probes to the restricted measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def SameProbes (μ ν : Measure E) (O : Set E) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → Function.support f ⊆ O →
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ν

theorem SameProbes.restrict_eq {μ ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {O : Set E} (h : SameProbes μ ν O) {U : Set E}
    (ho : IsOpen U) (hu : U ⊆ O) (hk : IsCompact (closure U)) :
    μ.restrict U = ν.restrict U := by
  symm
  refine Measure.ext_of_generateFrom_of_iUnion {s | IsOpen s} (fun _ ↦ Set.univ)
    (BorelSpace.measurable_eq) isPiSystem_isOpen (Set.iUnion_const _) (fun _ ↦ isOpen_univ)
    (fun _ ↦ ?_) (fun s hs ↦ ?_)
  · rw [Measure.restrict_apply_univ]
    exact ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne
  change IsOpen s at hs
  obtain ⟨f,hf,ht⟩ := open_approximation (hs.inter ho)
    (hk.closure_of_subset (Set.inter_subset_right.trans subset_closure))
  rw [Measure.restrict_apply hs.measurableSet,Measure.restrict_apply hs.measurableSet]
  have he : (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) =
      (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂ν) :=
    funext fun n ↦ h _ (hf n).1 (hf n).2.1
      ((hf n).2.2.1.trans (Set.inter_subset_right.trans hu)) (hf n).2.2.2
  exact tendsto_nhds_unique (ht ν) (he ▸ ht μ)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
