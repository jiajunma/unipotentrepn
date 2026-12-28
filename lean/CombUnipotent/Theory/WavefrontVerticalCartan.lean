import CombUnipotent.Theory.WavefrontVerticalProduct

/-! # The matrix topology on the real compact group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def compactMatrix (k : C.compactGroup) : Chart V :=
  chart k.val.toLinearMap

def adjointMatrix (C : ClassicalSpace V) : Chart V →ₗ[ℂ] Chart V :=
  chart.toLinearMap.comp ((C.bilAdjoint C).comp chart.symm.toLinearMap)

theorem compactMatrix_mul (k l : C.compactGroup) :
    compactMatrix (k*l) = matrixMul (compactMatrix k) (compactMatrix l) := by
  rw [compactMatrix,compactMatrix,compactMatrix,matrixMul_apply]
  rfl

theorem compactMatrix_inv (k : C.compactGroup) :
    compactMatrix k⁻¹ = adjointMatrix C (compactMatrix k) := by
  change chart k.val.symm.toLinearMap =
    chart (C.bilAdjoint C (chart.symm (chart k.val.toLinearMap)))
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg chart
  apply C.bilAdjoint_unique
  intro x y
  simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using
    k.prop.1.1 x (k.val.symm y)

@[instance_reducible] def compactTopology (C : ClassicalSpace V) : TopologicalSpace C.compactGroup :=
  TopologicalSpace.induced compactMatrix inferInstance

attribute [local instance] compactTopology

theorem compact_embedding (C : ClassicalSpace V) :
    IsEmbedding (compactMatrix (C := C)) := by
  refine ⟨⟨rfl⟩,fun k l h ↦ ?_⟩
  exact Subtype.ext (LinearEquiv.toLinearMap_injective (chart.injective h))

theorem compactTopologicalGroup (C : ClassicalSpace V) : IsTopologicalGroup C.compactGroup where
  continuous_mul := by
    apply (compact_embedding C).continuous_iff.mpr
    change Continuous (fun p : C.compactGroup × C.compactGroup ↦ compactMatrix (p.1 * p.2))
    simp only [compactMatrix_mul]
    have hc := (compact_embedding C).continuous
    have hp : Continuous (fun p : C.compactGroup × C.compactGroup ↦
        (compactMatrix p.1, compactMatrix p.2)) :=
      (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
    have hh := (matrixMul_continuous (V := V)).comp hp
    simpa only [Function.comp_def,Function.uncurry] using hh
  continuous_inv := by
    apply (compact_embedding C).continuous_iff.mpr
    change Continuous (fun k : C.compactGroup ↦ compactMatrix k⁻¹)
    simp only [compactMatrix_inv]
    exact (adjointMatrix C).continuous_of_finiteDimensional.comp (compact_embedding C).continuous

end BMSZ.Theory.WavefrontRow.Incidence.Germs
