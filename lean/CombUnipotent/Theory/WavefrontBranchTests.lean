import CombUnipotent.Theory.WavefrontBranchMeasure

/-! # The local orbital density on positive test functions -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable (hp : Isotropic C P)

/-- The test identity on one flag patch. It involves no other branch,
cycle coefficient or induced character. -/
def BranchIntegrals (ν : Measure (Vertical C P)) (μ : Measure (Chart (middle C P)))
    (η : Measure (Chart V)) (A : Set (Submodule ℂ V)) (W : Set (Chart V)) : Prop :=
  ∀ f : Chart V → ℝ, Probe f → Function.support f ⊆ W → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
    (∫⁻ p in {p : Domain C P | mark p ∈ A}, ENNReal.ofReal (f (base hp p)) ∂μ.prod ν) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂η

variable {hp} {ν : Measure (Vertical C P)} {μ : Measure (Chart (middle C P))}
    {η : Measure (Chart V)} {A : Set (Submodule ℂ V)} {W : Set (Chart V)}

theorem BranchIntegrals.probes (h : BranchIntegrals hp ν μ η A W) :
    SameProbes (Measure.map (base hp) ((μ.prod ν).restrict {p | mark p ∈ A})) η W := by
  intro f hf hk hs hr
  have hm : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
    (ENNReal.continuous_ofReal.comp hf.continuous).measurable
  rw [lintegral_map hm (base_measurable hp)]
  exact h f ⟨hf,hk⟩ hs hr

theorem BranchIntegrals.liouville [IsFiniteMeasureOnCompacts η]
    (h : BranchIntegrals hp ν μ η A W) {O : Set (Chart V)}
    (ho : IsOpen O) (hu : O ⊆ W) (hk : IsCompact (closure O)) :
    Measure.map (base hp) ((μ.prod ν).restrict (piece hp A O)) = η.restrict O := by
  have he := h.probes.restrict_eq ho hu hk
  rw [Measure.restrict_map (base_measurable hp) ho.measurableSet,
    Measure.restrict_restrict (base_measurable hp ho.measurableSet),Set.inter_comm] at he
  exact he

end BMSZ.Theory.WavefrontRow.Incidence.Germs
