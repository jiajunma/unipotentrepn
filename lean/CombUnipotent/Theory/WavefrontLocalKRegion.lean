import CombUnipotent.Theory.WavefrontLocalKTransition

/-! # The open flag image of a parameter patch -/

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

def FlagReading.covered (A : Set (realRadical C P)) : Set C.compactGroup :=
  {g | ∃ z ∈ r.domain, z ∈ A ∧ flagOf P (k z) = flagOf P g}

def FlagReading.region (A : Set (realRadical C P)) : Set (Submodule ℂ V) :=
  (flagOf P '' (r.covered A)ᶜ)ᶜ

variable (A : Set (realRadical C P))

theorem FlagReading.region_iff (g : C.compactGroup) :
    flagOf P g ∈ r.region A ↔ ∃ z ∈ r.domain, z ∈ A ∧ flagOf P (k z) = flagOf P g := by
  constructor
  · intro hg
    by_contra hn
    exact hg ⟨_,hn,rfl⟩
  rintro ⟨z,hz,ha,e⟩ ⟨g',hg,he⟩
  exact hg ⟨_,hz,ha,e.trans he.symm⟩

theorem FlagReading.open_covered (ha : IsOpen A) : IsOpen (r.covered A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro g ⟨z,hz,hz',he⟩
  obtain ⟨q,hq,h⟩ := r.transition g hz he
  have hw := h.self_of_nhds
  have hm : q (compactMatrix g) ∈ A := by
    rw [r.injective hw.1 hz (hw.2.trans he.symm)]
    exact hz'
  have hc := hq.continuousAt.comp ((compact_embedding C).continuous.continuousAt (x := g))
  filter_upwards [h,hc.preimage_mem_nhds (ha.mem_nhds hm)] with t ht hq'
  exact ⟨_,ht.1,hq',ht.2⟩

theorem FlagReading.open_region (ha : IsOpen A) : IsOpen (r.region A) := by
  have : T2Space (Submodule ℂ V) :=
    (Topology.IsEmbedding.induced projection_injective).t2Space
  exact (((r.open_covered A ha).isClosed_compl.isCompact.image
    (compact_flag_continuous C P)).isClosed).isOpen_compl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
