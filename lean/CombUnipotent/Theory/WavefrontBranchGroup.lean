import CombUnipotent.Theory.WavefrontVerticalCartan

/-! # The full real isometry group in matrix coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def groupMatrix (k : C.realGroup) : Chart V :=
  chart k.val.toLinearMap

theorem groupMatrix_mul (k l : C.realGroup) :
    groupMatrix (k*l) = matrixMul (groupMatrix k) (groupMatrix l) := by
  rw [groupMatrix,groupMatrix,groupMatrix,matrixMul_apply]
  rfl

theorem groupMatrix_inv (k : C.realGroup) :
    groupMatrix k⁻¹ = adjointMatrix C (groupMatrix k) := by
  change chart k.val.symm.toLinearMap =
    chart (C.bilAdjoint C (chart.symm (chart k.val.toLinearMap)))
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg chart
  apply C.bilAdjoint_unique
  intro x y
  simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using
    k.prop.1 x (k.val.symm y)

@[instance_reducible] def groupTopology (C : ClassicalSpace V) : TopologicalSpace C.realGroup :=
  TopologicalSpace.induced groupMatrix inferInstance

attribute [local instance] groupTopology

theorem group_embedding (C : ClassicalSpace V) :
    IsEmbedding (groupMatrix (C := C)) := by
  refine ⟨⟨rfl⟩,fun k l h ↦ ?_⟩
  exact Subtype.ext (LinearEquiv.toLinearMap_injective (chart.injective h))

theorem groupTopologicalGroup (C : ClassicalSpace V) : IsTopologicalGroup C.realGroup where
  continuous_mul := by
    apply (group_embedding C).continuous_iff.mpr
    change Continuous (fun p : C.realGroup × C.realGroup ↦ groupMatrix (p.1 * p.2))
    simp only [groupMatrix_mul]
    have hc := (group_embedding C).continuous
    have hp : Continuous (fun p : C.realGroup × C.realGroup ↦
        (groupMatrix p.1, groupMatrix p.2)) :=
      (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
    have hh := (matrixMul_continuous (V := V)).comp hp
    simpa only [Function.comp_def,Function.uncurry] using hh
  continuous_inv := by
    apply (group_embedding C).continuous_iff.mpr
    change Continuous (fun k : C.realGroup ↦ groupMatrix k⁻¹)
    simp only [groupMatrix_inv]
    exact (adjointMatrix C).continuous_of_finiteDimensional.comp (group_embedding C).continuous

end BMSZ.Theory.WavefrontRow.Incidence.Germs
