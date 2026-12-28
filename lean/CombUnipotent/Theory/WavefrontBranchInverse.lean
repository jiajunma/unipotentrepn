import CombUnipotent.Theory.WavefrontBranchSeparate
import CombUnipotent.Theory.WavefrontSheetLocal

/-! # An injective neighbourhood over every actual top flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup group_sigmaCompact flagTopology

theorem inverse_near {hp : Isotropic C P} (ht : RealElement C T) (hc : HasColumns T zs)
    (hf : (flags hp N T).Finite) {Q : Submodule ℂ V} (hq : Q ∈ flags hp N T)
    {U : Set (Submodule ℂ V)} (hu : U ∈ 𝓝 Q) :
    ∃ A ⊆ U, IsOpen A ∧ Q ∈ A ∧
      ∃ O : Set (Chart V), IsOpen O ∧ chart T ∈ O ∧
        ∀ x ∈ O, x ∈ stratum (RealClasses.ofMatrix ht hc) →
          ∃! R, R ∈ flags hp N (chart.symm x) ∧ R ∈ A := by
  obtain ⟨A,hA,ho,ha,h⟩ := flag_separate C hf hq hu
  let W : Set C.realGroup := {g | ∃! R,
    R ∈ (fun P ↦ P.map g.val.toLinearMap) '' flags hp N T ∧ R ∈ A}
  let z := RealClasses.ofMatrix ht hc
  let t : stratum z := ⟨chart T,chart_mem ht hc⟩
  have hw : W ∈ 𝓝 1 := h
  have hd : ∀ᶠ x in 𝓝 (chart T), x ∈ stratum z → ∃ g ∈ W, groupConj g (chart T) = x :=
    orbit_lift t hw
  obtain ⟨O,hO,hO',hT⟩ := mem_nhds_iff.mp hd
  refine ⟨A,hA,ho,ha,O,hO',hT,fun x hx hz ↦ ?_⟩
  obtain ⟨g,hg,rfl⟩ := hO hx hz
  rw [flags_conj,LinearEquiv.symm_apply_apply]
  exact hg

end BMSZ.Theory.WavefrontRow.Incidence.Germs
