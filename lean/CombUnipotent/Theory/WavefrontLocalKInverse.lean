import CombUnipotent.Theory.WavefrontLocalKReading

/-! # The chosen flag parameters are locally inverse -/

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

theorem FlagReading.left (z : realRadical C P) (hz : z ∈ r.domain) :
    r.read (compactMatrix (k z)) = z :=
  ((r.local_iff z hz).self_of_nhds z hz).mp rfl

theorem FlagReading.injective : Set.InjOn (fun z ↦ flagOf P (k z)) r.domain := by
  intro x hx y hy h
  exact (r.left x hx).symm.trans (((r.local_iff x hx).self_of_nhds y hy).mp h)

theorem FlagReading.right (z : realRadical C P) (hz : z ∈ r.domain) :
    ∀ᶠ g in 𝓝 (k z), r.read (compactMatrix g) ∈ r.domain ∧
      flagOf P (k (r.read (compactMatrix g))) = flagOf P g := by
  have hc := (r.smooth z hz).continuousAt.comp
    ((compact_embedding C).continuous.continuousAt (x := k z))
  have hm : r.read (compactMatrix (k z)) ∈ r.domain := by rwa [r.left z hz]
  filter_upwards [r.local_iff z hz,hc.preimage_mem_nhds (r.open_domain.mem_nhds hm)]
    with g he hg
  exact ⟨hg,((he _ hg).mpr rfl).symm⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
