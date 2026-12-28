import CombUnipotent.Theory.WavefrontSheetPoints

/-! # Separating flags by their orthogonal projectors -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

abbrev Frame (V : Type) [AddCommGroup V] [Module ℂ V] :=
  EuclideanSpace ℂ (Fin (finrank ℂ V))

def frame : V ≃ₗ[ℂ] Frame V :=
  (Module.finBasis ℂ _).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm

def projection (Q : Submodule ℂ V) : Chart (Frame V) :=
  chart (Q.map frame.toLinearMap).starProjection.toLinearMap

theorem projection_injective : Function.Injective (projection (V := V)) := by
  intro P Q h
  have h' := congrArg LinearMap.range (chart.injective h)
  simp only [Submodule.range_starProjection] at h'
  exact Submodule.map_injective_of_injective (f := frame.toLinearMap) frame.injective h'

@[instance_reducible] def flagTopology (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : TopologicalSpace (Submodule ℂ V) :=
  TopologicalSpace.induced projection inferInstance

theorem separate {S : Set (Submodule ℂ V)} (hS : S.Finite) :
    ∃ U : Submodule ℂ V → Set (Submodule ℂ V),
      (∀ Q, U Q ∈ @nhds _ (flagTopology V) Q) ∧ S.PairwiseDisjoint U := by
  let := flagTopology V
  have : T2Space (Submodule ℂ V) :=
    (Topology.IsEmbedding.induced projection_injective).t2Space
  obtain ⟨U,hU,hd⟩ := hS.t2_separation
  exact ⟨U,fun Q ↦ (hU Q).2.mem_nhds (hU Q).1,hd⟩

end BMSZ.Theory.WavefrontRow.Incidence
