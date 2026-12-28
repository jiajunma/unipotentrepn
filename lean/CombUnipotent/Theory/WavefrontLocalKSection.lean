import CombUnipotent.Theory.WavefrontLocalKRegion

/-! # Continuity of the inverse flag parameter and the section -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {k : realRadical C P → C.compactGroup}
  (r : FlagReading hp k)

theorem FlagReading.parameter (z : realRadical C P) (hz : z ∈ r.domain)
    (W : Set (realRadical C P)) (hw : W ∈ 𝓝 z) :
    ∃ B ∈ 𝓝 (flagOf P (k z)), ∀ t ∈ r.domain, flagOf P (k t) ∈ B → t ∈ W := by
  obtain ⟨A,hA,ho,hm⟩ := mem_nhds_iff.mp hw
  refine ⟨r.region A,(r.open_region A ho).mem_nhds ((r.region_iff A _).mpr ⟨z,hz,hm,rfl⟩),?_⟩
  intro t ht he
  obtain ⟨s,hs,hs',e⟩ := (r.region_iff A _).mp he
  rw [← r.injective hs ht e]
  exact hA hs'

theorem FlagReading.section_continuous (hk : Continuous k)
    (z : realRadical C P) (hz : z ∈ r.domain)
    (W : Set C.compactGroup) (hw : W ∈ 𝓝 (k z)) :
    ∃ B ∈ 𝓝 (flagOf P (k z)), ∀ t ∈ r.domain, flagOf P (k t) ∈ B → k t ∈ W :=
  r.parameter z hz _ (hk.continuousAt.preimage_mem_nhds hw)

theorem FlagReading.flag (z : realRadical C P) (hz : z ∈ r.domain) :
    flagOf P (k z) ∈ r.region Set.univ :=
  (r.region_iff _ _).mpr ⟨z,hz,trivial,rfl⟩

theorem FlagReading.cover (g : C.compactGroup) (hg : flagOf P g ∈ r.region Set.univ) :
    ∃ z ∈ r.domain, flagOf P (k z) = flagOf P g := by
  obtain ⟨z,hz,_,he⟩ := (r.region_iff _ _).mp hg
  exact ⟨z,hz,he⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
