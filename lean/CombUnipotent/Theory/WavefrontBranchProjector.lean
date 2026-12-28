import CombUnipotent.Theory.WavefrontBranchGraph

/-! # A continuous matrix of orthogonal projectors on translates of a fixed plane -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

open scoped ComplexInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace H]

variable (S : Submodule ℂ E)

theorem projector_characterization (e : E ≃ₗ[ℂ] E) (B : E →L[ℂ] E) :
    B = (S.map e.toLinearMap).starProjection ↔
      ∀ x : E, e.symm (B x) ∈ S ∧ ∀ w : S, ⟪x - B x,e w.val⟫ = 0 := by
  constructor
  · rintro rfl x
    refine ⟨(S.mem_map_equiv).mp (Submodule.starProjection_apply_mem _ _),fun w ↦ ?_⟩
    exact (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      (e w.val) ⟨_,w.prop,rfl⟩
  intro h
  ext x
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((S.mem_map_equiv).mpr (h x).1) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact (h x).2 ⟨_,hw⟩

theorem projector_bound : ‖S.starProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact S.norm_starProjection_apply_le x

end BMSZ.Theory.WavefrontRow.Incidence.Germs
