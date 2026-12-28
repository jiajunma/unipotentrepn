import CombUnipotent.Theory.WavefrontKAverage

/-! # A finite positive test for the two quotient measures -/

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

def cutoff (P : Submodule ℂ V) (A : Set (Submodule ℂ V)) (I : C.compactGroup → ℝ≥0∞) : C.compactGroup → ℝ≥0∞ :=
  Set.indicator {k | flagOf P k ∈ A} I

variable {A : Set (Submodule ℂ V)}

theorem window_cutoff (ho : IsOpen A) (h : A ⊆ p.region) (hi : Measurable I)
    (hm : ∀ k l, flagOf P k = flagOf P l → I k = I l) : p.Window (cutoff P A I) := by
  refine ⟨hi.indicator (ho.preimage (compact_flag_continuous C P)).measurableSet,?_,?_⟩
  · intro k l e
    simp only [cutoff,Set.indicator,Set.mem_ofPred_eq,e,hm k l e]
  intro k e
  exact Set.indicator_of_notMem (s := {g | flagOf P g ∈ A}) (a := k) (fun t ↦ e (h t)) I

def probe (C : ClassicalSpace V) (P : Submodule ℂ V) (A : Set (Submodule ℂ V)) : C.compactGroup → ℝ≥0∞ :=
  cutoff P A (fun _ ↦ 1)

theorem probe_mass (ho : IsOpen A) (hz : flagOf P (p.rep 0) ∈ A) :
    0 < (∫⁻ k, probe C P A k ∂compactHaar C) ∧ (∫⁻ k, probe C P A k ∂compactHaar C) < ⊤ := by
  have h : IsOpen {k : C.compactGroup | flagOf P k ∈ A} :=
    ho.preimage (compact_flag_continuous C P)
  unfold probe cutoff
  rw [lintegral_indicator h.measurableSet, setLIntegral_const,one_mul]
  exact ⟨h.measure_pos _ ⟨p.rep 0,hz⟩,measure_lt_top _ _⟩

theorem probe_pos (ho : IsOpen A) (hz : flagOf P (p.rep 0) ∈ A) :
    0 < p.integral (probe C P A) := by
  have hm : Measurable (probe C P A) :=
    measurable_const.indicator (ho.preimage (compact_flag_continuous C P)).measurableSet
  have h : ContinuousAt (fun x ↦ flagOf P (p.rep x)) 0 :=
    (compact_flag_continuous C P).continuousAt.comp (p.differential _ p.zero_mem).continuous
  unfold integral
  rw [lintegral_pos_iff_support (f := fun x ↦ probe C P A (p.rep x) * p.weight x)
    ((hm.comp p.measurable).mul p.weight_measurable),
    Measure.restrict_apply' p.open_domain.measurableSet]
  apply Measure.measure_pos_of_mem_nhds _ (x := 0)
  apply inter_mem _ (p.open_domain.mem_nhds p.zero_mem)
  filter_upwards [h (ho.mem_nhds hz)] with x hx
  change probe C P A (p.rep x) * p.weight x ≠ 0
  change flagOf P (p.rep x) ∈ A at hx
  simpa only [weight,probe,cutoff,Set.indicator,Set.mem_ofPred_eq,ite_eq_left hx,one_mul] using
    (ENNReal.ofReal_pos.mpr (p.velocity x).jacobian_pos).ne'

end CompactDomain
end BMSZ.Theory.WavefrontRow.Incidence.Germs
