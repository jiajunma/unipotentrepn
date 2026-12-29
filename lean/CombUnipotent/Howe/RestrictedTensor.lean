import CombUnipotent.Howe.RestrictedMaps
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Recovering algebraic tensors by compact-finite contraction

The separating property suffices for injectivity. For the range use
a single finite-dimensional subspace of the first factor, independent
of the linear functional on the second factor.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable (M : HC s X)

def slice : X ⊗[ℂ] Y →ₗ[ℂ] M.restricted →ₗ[ℂ] Y :=
  TensorProduct.lift {
    toFun := fun x ↦ ({
      toFun := fun l ↦ l.val x • LinearMap.id (R := ℂ) (M := Y)
      map_add' := by intros; simp [add_smul]
      map_smul' := by intros; simp [mul_smul] } : M.restricted →ₗ[ℂ] Module.End ℂ Y).flip
    map_add' := by intros; ext; simp [add_smul]
    map_smul' := by intros; ext; simp [mul_smul] }

theorem slice_pure (x : X) (y : Y) (l : M.restricted) :
    M.slice (x ⊗ₜ[ℂ] y) l = l.val x • y := rfl

theorem eval_slice (v : X ⊗[ℂ] Y) (l : M.restricted) (D : Dual ℂ Y) :
    D (M.slice v l) =
      l.val ((TensorProduct.rid ℂ X) (D.lTensor X v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp [slice_pure,mul_comm]
  | add v w hv hw => simp [hv,hw]

variable [FiniteDimensional ℂ V] (hs : ClassicalCover s)

include hs in
theorem slice_injective : Function.Injective (M.slice (Y := Y)) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have h (D : Dual ℂ Y) : (TensorProduct.rid ℂ X) (D.lTensor X v) = 0 := by
    apply M.evaluation_injective hs
    rw [map_zero]
    apply LinearMap.ext
    intro l
    change l.val _ = 0
    rw [← eval_slice,LinearMap.mem_ker.mp hv]
    exact map_zero D
  let b := Module.Free.chooseBasis ℂ X
  let c := Module.Free.chooseBasis ℂ Y
  change v = 0
  apply (b.tensorProduct c).repr.injective
  rw [map_zero]
  ext ⟨i,j⟩
  have e (z : X ⊗[ℂ] Y) : (b.tensorProduct c).repr z (i,j) =
      b.coord i ((TensorProduct.rid ℂ X) ((c.coord j).lTensor X z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [Basis.tensorProduct_repr_tmul_apply]
    | add z w hz hw => simp [hz,hw]
  simp [e,h]

include hs in
theorem in_slice {S : Submodule ℂ X} [FiniteDimensional ℂ S]
    (f : M.restricted →ₗ[ℂ] Y) (h : ∀ l : M.restricted, (∀ x ∈ S, l.val x = 0) → f l = 0) :
    f ∈ LinearMap.range M.slice := by
  let r := (M.evaluation.comp S.subtype).flip
  have hr : Function.Surjective r :=
    finite_evaluations _ ((M.evaluation_injective hs).comp S.subtype_injective)
  obtain ⟨q,hq⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  let b := Module.finBasis ℂ S
  refine ⟨∑ i, (b i).val ⊗ₜ[ℂ] f (q (b.coord i)),LinearMap.ext fun l ↦ ?_⟩
  simp only [map_sum,LinearMap.sum_apply,slice_pure]
  have e : f (q (r l)) = f l := by
    rw [← sub_eq_zero,← map_sub]
    apply h
    intro x hx
    have he : r (q (r l) - l) = 0 := by
      rw [map_sub,← LinearMap.comp_apply,hq,LinearMap.id_apply,sub_self]
    exact DFunLike.congr_fun he (⟨x,hx⟩ : S)
  have u := congrArg (f.comp q) (b.sum_dual_apply_smul_coord (r l))
  rw [map_sum] at u
  simp only [map_smul,LinearMap.comp_apply,e] at u
  exact u

end BMSZ.AC.HC
