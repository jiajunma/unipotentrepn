import CombUnipotent.Theory.WavefrontVerticalClosed

/-! # Compactness and the Borel structure in matrix coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

theorem compact_range_compact (C : ClassicalSpace V) :
    IsCompact (Set.range (compactMatrix (C := C))) := by
  obtain ⟨a,ha⟩ := (matrix_bounds C).1
  apply IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Chart V) a) (compact_range_closed C)
  rintro _ ⟨k,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ha k

attribute [local instance] compactTopology compactTopologicalGroup

theorem compactSpace (C : ClassicalSpace V) : CompactSpace C.compactGroup := by
  constructor
  rw [(compact_embedding C).isCompact_iff,Set.image_univ]
  exact compact_range_compact C

theorem compactT2 (C : ClassicalSpace V) : T2Space C.compactGroup :=
  (compact_embedding C).t2Space

theorem compactCountable (C : ClassicalSpace V) : SecondCountableTopology C.compactGroup :=
  (compact_embedding C).isInducing.secondCountableTopology

@[instance_reducible] def compactMeasurable (C : ClassicalSpace V) : MeasurableSpace C.compactGroup :=
  borel C.compactGroup

attribute [local instance] compactSpace compactT2 compactCountable compactMeasurable

theorem compactBorel (C : ClassicalSpace V) : BorelSpace C.compactGroup := ⟨rfl⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
