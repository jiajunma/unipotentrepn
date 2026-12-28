import CombUnipotent.Theory.WavefrontFourierTrace
import CombUnipotent.Theory.WavefrontFourierSubspace

/-! # Inversion for the real Lie algebra in the trace pairing of Appendix A -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def ambientHaar {S : Submodule ℝ (Chart V)} (μ : Measure S) : Measure (Chart V) :=
  μ.map (Subtype.val : S → Chart V)

omit [FiniteDimensional ℂ V] in
theorem ambient_supported {S : Submodule ℝ (Chart V)} (μ : Measure S) :
    ∀ᵐ x ∂ambientHaar μ, x ∈ S := by
  apply ae_map_iff (measurable_subtypeVal.aemeasurable)
    S.isClosed_of_finiteDimensional.measurableSet |>.mpr
  exact Eventually.of_forall Subtype.property

theorem real_inversion (μ : Measure (realLie C)) [μ.IsAddHaarMeasure]
    (f : Chart V → ℝ) (hf : Probe f) :
    ∃ φ : 𝓢(Chart V,ℂ),
      ∀ y, RealElement C (chart.symm y) → fourier (ambientHaar μ) φ y = f y := by
  obtain ⟨φ,hφ⟩ := subspace_inversion (realLie C) μ tracePhase
    (tracePhase_right C) f hf.1 hf.2
  refine ⟨φ,fun y hy ↦ ?_⟩
  exact (congrArg Complex.re (hφ y hy)).trans (Complex.ofReal_re _)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
