import Mathlib.LinearAlgebra.TensorProduct.Basis
import CombUnipotent.LeviExtension.CompactModelFunctions

/-! # Vector coefficients as algebraic tensors of representative functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Module
open scoped Classical TensorProduct

variable {L V : Type} [Group L] [TopologicalSpace L]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Interpret a tensor of a representative function and a vector
as an actual section. -/
def compactTensor (L V : Type) [Group L] [TopologicalSpace L]
    [AddCommGroup V] [Module ℂ V] :
    compactCoefficients L ℂ ⊗[ℂ] V →ₗ[ℂ] (L → V) :=
  TensorProduct.lift
    { toFun := fun f ↦ LinearMap.pi fun l ↦ f.val l • LinearMap.id
      map_add' := by
        intro f g
        ext v l
        exact add_smul (f.val l) (g.val l) v
      map_smul' := by
        intro c f
        ext v l
        exact mul_smul c (f.val l) v }

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] in
theorem compactTensor_pure (f : compactCoefficients L ℂ) (v : V) (l : L) :
    compactTensor L V (f ⊗ₜ[ℂ] v) l = f.val l • v := rfl

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] in
theorem compactTensor_coord {ι : Type} [DecidableEq ι] (b : Basis ι ℂ V) (i : ι)
    (t : compactCoefficients L ℂ ⊗[ℂ] V) (l : L) :
    ((TensorProduct.equivFinsuppOfBasisRight b t) i).val l =
      b.repr (compactTensor L V t l) i := by
  induction t using TensorProduct.inductionOn with
  | tmul f v =>
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,compactTensor_pure]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, map_smul,
      smul_apply]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add,add_apply,Submodule.coe_add,Pi.add_apply,hx,hy]

theorem compactTensor_injective (L V : Type) [Group L] [TopologicalSpace L]
    [AddCommGroup V] [Module ℂ V] : Function.Injective (compactTensor L V) := by
  intro x y h
  let b := Basis.ofVectorSpace ℂ V
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext l
  exact (compactTensor_coord b i x l).trans
    ((congrArg (fun f : L → V ↦ b.repr (f l) i) h).trans (compactTensor_coord b i y l).symm)

theorem compactTensor_mem (t : compactCoefficients L ℂ ⊗[ℂ] V) :
    compactTensor L V t ∈ compactCoefficients L V := by
  induction t using TensorProduct.inductionOn with
  | tmul f v =>
    exact compactCoefficients_map f.prop ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end BMSZ.Theory.LeviExtension
