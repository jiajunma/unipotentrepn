import CombUnipotent.Theory.MixedParameterExtract

/-! # The general linear group is the full centralizer of the real structure -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar
open Module LinearMap Matrix ClassicalSpace
variable {K U ι : Type} [DivisionRing K] [AddCommGroup U] [Module ℂ U] [Fintype ι] [DecidableEq ι]
  {J : U →ₗ⋆[ℂ] U} (d : Scalar K J)


def action : GL ι K →* centralizing (space ι J) where
  toFun A := ⟨{
    toLinearMap := d.matrix A.val
    invFun := d.matrix A.inv
    left_inv := fun x ↦ by
      change d.matrix A.inv (d.matrix A.val x) = _
      rw [← d.mul,A.inv_val,d.one]
      rfl
    right_inv := fun x ↦ by
      change d.matrix A.val (d.matrix A.inv x) = _
      rw [← d.mul,A.val_inv,d.one]
      rfl },d.intertwines A.val⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    change d.matrix (1 : Matrix ι ι K) x = x
    rw [d.one]
    rfl
  map_mul' A B := by
    apply Subtype.ext
    apply LinearEquiv.ext
    exact d.mul A.val B.val

theorem action_apply (A : GL ι K) (x : ι → U) (i : ι) :
    (d.action A).val x i = ∑ j, d.act (A.val i j) (x j) := rfl

theorem bijective : Function.Bijective (d.action (ι := ι)) := by
  constructor
  · intro A B h
    apply Units.ext
    exact d.faithful_matrix (congrArg (fun f ↦ f.val.toLinearMap) h)
  intro g
  obtain ⟨A,hA⟩ := d.exhaustive_matrix g.val.toLinearMap g.property
  obtain ⟨B,hB⟩ := d.exhaustive_matrix g.val.symm.toLinearMap
    ((centralizing (space ι J)).inv_mem g.property)
  have ab : A*B = 1 := by
    apply d.faithful_matrix
    apply LinearMap.ext
    intro x
    rw [d.mul,hA,hB,d.one]
    exact g.val.apply_symm_apply x
  have ba : B*A = 1 := by
    apply d.faithful_matrix
    apply LinearMap.ext
    intro x
    rw [d.mul,hA,hB,d.one]
    exact g.val.symm_apply_apply x
  refine ⟨⟨A,B,ab,ba⟩,?_⟩
  apply Subtype.ext
  exact LinearEquiv.ext (LinearMap.congr_fun hA)

def group : GL ι K ≃* centralizing (space ι J) := MulEquiv.ofBijective d.action d.bijective

end Scalar

end BMSZ.Theory.MixedParameter
