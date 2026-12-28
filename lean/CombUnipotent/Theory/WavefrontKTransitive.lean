import CombUnipotent.Theory.WavefrontPatchCompact
import CombUnipotent.Orbit.FlagConjugacy
import CombUnipotent.Orbit.NullComplement

/-! # Compact transitivity and small open regions on the flag orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {c : ℝ≥0}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

/-- The compact transitivity needed in the incidence integral holds
also when the two isotropic spaces have dimension zero. -/
theorem flagOf_transitive (hp : Isotropic C P) (g : C.realGroup) :
    ∃ k : C.compactGroup, flagOf P k = P.map g.val.toLinearMap := by
  obtain ⟨k,hk,e⟩ := hp.compact_transitive (hp.map g.prop) (g.val.finrank_map_eq P).symm
  exact ⟨⟨k,hk⟩,e⟩

omit [FiniteDimensional ℂ V] in
theorem flagOf_mul (k l : C.compactGroup) :
    flagOf P (k*l) = (flagOf P l).map k.val.toLinearMap := by
  rw [flagOf,flagOf,← Submodule.map_comp]
  rfl

omit [FiniteDimensional ℂ V] in
theorem flagOf_mul_iff (k l t : C.compactGroup) :
    flagOf P (k*l) = flagOf P (k*t) ↔ flagOf P l = flagOf P t := by
  rw [flagOf_mul,flagOf_mul]
  exact (Submodule.map_injective_of_injective (f := k.val.toLinearMap) k.val.injective).eq_iff

/-- Push an open saturated set along the orbit quotient by taking the
complement of the image of its compact complement. -/
theorem flagOf_open {U : Set C.compactGroup} (hu : IsOpen U)
    (h : ∀ k l, flagOf P k = flagOf P l → k ∈ U → l ∈ U) :
    ∃ A : Set (Submodule ℂ V), IsOpen A ∧ ∀ k : C.compactGroup, flagOf P k ∈ A ↔ k ∈ U := by
  let : T2Space (Submodule ℂ V) :=
    (Topology.IsEmbedding.induced projection_injective).t2Space
  refine ⟨(flagOf P '' Uᶜ)ᶜ,?_,?_⟩
  · exact (hu.isClosed_compl.isCompact.image (compact_flag_continuous C P)).isClosed.isOpen_compl
  · intro k
    constructor
    · exact fun e ↦ Classical.byContradiction fun f ↦ e ⟨k,f,rfl⟩
    · rintro e ⟨l,u,d⟩
      exact u (h k l d.symm e)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
