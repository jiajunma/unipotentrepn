import CombUnipotent.Analysis.IntegralFockNative
import CombUnipotent.Analysis.CartanLieDimension

/-! # Coordinates of the real noncompact tangent space -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

abbrev Room (C : ClassicalSpace V) := Schrodinger.Index C → ℝ

private theorem real_li (C : ClassicalSpace V) :
    LinearIndependent ℝ (fun i : Schrodinger.Index C ↦ noncompactVector i) := by
  apply LinearIndependent.of_comp (noncompact C).subtype
  have h := (vectors C).linearIndependent.map' C.p.subtype C.p.ker_subtype
  apply h.restrict_scalars
  intro x y he
  simpa using he

def realBasis (C : ClassicalSpace V) :
    Module.Basis (Schrodinger.Index C) ℝ (noncompact C) :=
  Module.Basis.mk (real_li C) ((real_li C).span_eq_top_of_card_eq_finrank'
    ((real_li C).fintype_card_le_finrank.antisymm (by
      rw [Fintype.card_fin]
      exact noncompact_dim C))).ge

def readMatrix (C : ClassicalSpace V) : Mat V →L[ℝ] Room C :=
  (((realBasis C).equivFun.toLinearMap.exists_extend.choose).comp
    (matrices C).symm.toLinearMap).toContinuousLinearMap

theorem readMatrix_eq (z : noncompact C) :
    readMatrix C (matrices C z.val) = (realBasis C).equivFun z := by
  let b := (realBasis C).equivFun.toLinearMap
  change b.exists_extend.choose ((matrices C).symm (matrices C z.val)) = _
  rw [AlgEquiv.symm_apply_apply]
  exact DFunLike.congr_fun b.exists_extend.choose_spec z

theorem readMatrix_inj {x y : Module.End ℂ V} (hx : x ∈ noncompact C) (hy : y ∈ noncompact C)
    (he : readMatrix C (matrices C x) = readMatrix C (matrices C y)) : x = y := by
  apply congrArg (noncompact C).subtype
    (show (⟨x,hx⟩ : noncompact C) = ⟨y,hy⟩ from ?_)
  apply (realBasis C).equivFun.injective
  rw [← readMatrix_eq,← readMatrix_eq]
  exact he

theorem readMatrix_sum (u : Room C) :
    readMatrix C (∑ i, u i • directions i) = u := by
  have h : matrices C ((realBasis C).equivFun.symm u).val = ∑ i, u i • directions i := by
    rw [Module.Basis.equivFun_symm_apply]
    simp only [realBasis,Module.Basis.mk_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      map_sum,map_smul]
    rfl
  rw [← h,readMatrix_eq,LinearEquiv.apply_symm_apply]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
