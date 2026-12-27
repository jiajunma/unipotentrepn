import CombUnipotent.Analysis.OpenCellGeometryKernelGramConstruction
import CombUnipotent.Analysis.DefiningCartanClosed

/-! # The proper graph hypothesis for the defining classical group -/

noncomputable section
namespace BMSZ.ClassicalSpace.MatrixModel
open Analysis.OpenCell.Induction.Packing Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {C : ClassicalSpace V} {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)


/-- The realification of the defining module. -/
def realMatrix : G →* (V →L[ℝ] V) where
  toFun g := (M.rep g).val.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  map_one' := by
    ext x
    change (M.rep 1).val x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change (M.rep (g*h)).val x = (M.rep g).val ((M.rep h).val x)
    rw [map_mul]
    rfl

def realMap (C : ClassicalSpace V) :
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ →ₗ[ℝ] (V →L[ℝ] V) where
  toFun m := ((Matrix.toLin C.polarBasis C.polarBasis m).toContinuousLinearMap).restrictScalars ℝ
  map_add' m n := by rw [map_add,map_add]; rfl
  map_smul' c m := by
    ext x
    change Matrix.toLin C.polarBasis C.polarBasis (c • m) x = c • Matrix.toLin C.polarBasis C.polarBasis m x
    exact DFunLike.congr_fun (((Matrix.toLin C.polarBasis C.polarBasis).toLinearMap.restrictScalars
      ℝ).map_smul c m) x

theorem realMap_injective (C : ClassicalSpace V) : Function.Injective (realMap C) := by
  intro m n he
  apply (Matrix.toLin C.polarBasis C.polarBasis).injective
  exact LinearMap.ext (fun x ↦ DFunLike.congr_fun he x)

variable {M}

theorem Native.proper_realMatrix (h : M.Native) : IsProperMap M.realMatrix := by
  have e : (M.realMatrix : G → V →L[ℝ] V) = realMap C ∘ M.matrix := by
    funext g
    simp only [Function.comp_apply,matrix,realMap,LinearMap.coe_mk,
      AddHom.coe_mk,Matrix.toLin_toMatrix]
    rfl
  rw [e]
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (realMap_injective C))).isProperMap.comp
      h.embedding.isProperMap

theorem Native.proper_graph [ContinuousInv G] (h : M.Native) : IsProperMap (graph M.realMatrix) := by
  have hp := h.proper_realMatrix
  have hc : Continuous (graph M.realMatrix) := hp.continuous.prodMk
    (hp.continuous.comp continuous_inv)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun s hs ↦ ?_⟩
  refine (hp.isCompact_preimage (hs.image continuous_fst)).of_isClosed_subset
    (hs.isClosed.preimage hc) ?_
  exact fun g hg ↦ ⟨graph M.realMatrix g,hg,rfl⟩

end BMSZ.ClassicalSpace.MatrixModel
