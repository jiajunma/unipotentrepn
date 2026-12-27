import CombUnipotent.Analysis.IntegralFockDoubleLine

/-! # Native topology on the real group of a defining space -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module
open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

def realMatrix : C.realGroup →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ where
  toFun g := LinearMap.toMatrix C.polarBasis C.polarBasis g.val.toLinearMap
  map_one' := LinearMap.toMatrix_id _
  map_mul' _ _ := LinearMap.toMatrix_mul C.polarBasis _ _

@[instance_reducible] def realTopology : TopologicalSpace C.realGroup := TopologicalSpace.induced C.realMatrix inferInstance

attribute [local instance] realTopology

def nativeModel : C.MatrixModel C.realGroup where
  rep := MulEquiv.refl _
  path p h := by
    apply continuous_induced_rng.mpr
    apply continuous_matrix
    intro i j
    change Continuous (fun t ↦ LinearMap.toMatrix C.polarBasis C.polarBasis (p t).val.toLinearMap i j)
    simp only [LinearMap.toMatrix_apply]
    exact h (C.polarBasis j) (C.polarBasis.coord i)

theorem nativeModel_native : C.nativeModel.Native := ⟨rfl⟩

theorem nativeModel_t2 : T2Space C.realGroup := C.nativeModel_native.embedding.isEmbedding.t2Space

theorem realMatrix_inv (g : C.realGroup) :
    C.realMatrix g⁻¹ =
      C.realMatrix C.inverter * (C.realMatrix g)ᴴ * C.realMatrix C.inverter⁻¹ := by
  have e : C.realMatrix (C.polarGram g) = (C.realMatrix g)ᴴ * C.realMatrix g :=
    C.nativeModel.gram_matrix g
  have he := congrArg (· * C.realMatrix g⁻¹) e
  rw [mul_assoc,← map_mul] at he
  rw [← map_mul,mul_inv_cancel,map_one,mul_one] at he
  rw [← he,← map_mul,← map_mul]
  simp only [polarGram,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

theorem nativeModel_group : IsTopologicalGroup C.realGroup := by
  have h : Continuous C.realMatrix := continuous_induced_dom
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_induced_rng.mpr
    simp only [Function.comp_def,map_mul]
    exact (h.comp continuous_fst).mul (h.comp continuous_snd)
  apply continuous_induced_rng.mpr
  rw [show (C.realMatrix ∘ Inv.inv) = _ from funext C.realMatrix_inv]
  exact (continuous_const.mul h.matrix_conjTranspose).mul continuous_const

end BMSZ.ClassicalSpace
