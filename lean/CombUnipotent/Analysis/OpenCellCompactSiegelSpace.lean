import CombUnipotent.Analysis.OpenCellCompactSiegelTrace

/-! # Linear equations for the Levi algebra and the abelian radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

structure Datum (I U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] where
  a : I → (U →L[ℝ] U)
  tau : I → I
  sign : ℝ
  transpose : ∀ i, ∃ j, adjoint (a i) = a j

namespace Datum
variable (D : Datum I U)

def dual (i : I) := adjoint (D.a (D.tau i))

def levi : Submodule ℝ (U →L[ℝ] U) where
  carrier := {A | ∀ i, A*D.a i = D.a i*A}
  zero_mem' := fun _ ↦ by rw [zero_mul,mul_zero]
  add_mem' {A B} h k i := by rw [add_mul,mul_add,h i,k i]
  smul_mem' r A h i := by rw [smul_mul_assoc,mul_smul_comm,h i]

def rad : Submodule ℝ (U →L[ℝ] U) where
  carrier := {Y | (∀ i, Y*D.dual i = D.a i*Y) ∧
    ∀ x y, ⟪Y y,x⟫_ℝ + D.sign * ⟪y,Y x⟫_ℝ = 0}
  zero_mem' := ⟨fun _ ↦ by rw [zero_mul,mul_zero],fun _ _ ↦ by simp⟩
  add_mem' {A B} h k := ⟨fun i ↦ by rw [add_mul,mul_add,h.1 i,k.1 i],fun x y ↦ by
    rw [add_apply,add_apply,inner_add_left,inner_add_right,mul_add,add_add_add_comm,h.2,k.2,zero_add]⟩
  smul_mem' r A h := ⟨fun i ↦ by rw [smul_mul_assoc,mul_smul_comm,h.1 i],fun x y ↦ by
    rw [smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,
      mul_left_comm D.sign,← mul_add,h.2,mul_zero]⟩

theorem stable (A : (U →L[ℝ] U)) (h : A ∈ D.levi) : adjoint A ∈ D.levi := by
  intro i
  obtain ⟨j,hj⟩ := D.transpose i
  have hx := congrArg adjoint (h j).symm
  rwa [adj_mul,adj_mul,← hj,adjoint_adjoint] at hx

theorem comm_dual (A : (U →L[ℝ] U)) (h : A ∈ D.levi) (i : I) :
    adjoint A*D.dual i = D.dual i*adjoint A := by
  have hx := congrArg adjoint (h (D.tau i)).symm
  rw [adj_mul,adj_mul] at hx
  exact hx

theorem mul_mem {A B : (U →L[ℝ] U)} (h : A ∈ D.levi) (k : B ∈ D.levi) : A*B ∈ D.levi := by
  intro i
  rw [mul_assoc,k i,← mul_assoc,h i,mul_assoc]

theorem congr_mem {A Y : (U →L[ℝ] U)} (h : A ∈ D.levi) (hY : Y ∈ D.rad) :
    A*Y*adjoint A ∈ D.rad := by
  constructor
  · intro i
    rw [mul_assoc,D.comm_dual A h,← mul_assoc,mul_assoc A,hY.1 i,← mul_assoc A,h i]
    simp only [mul_assoc]
  · intro x y
    simp only [mul_def,comp_apply]
    rw [← adjoint_inner_right A,← adjoint_inner_left A _ y]
    exact hY.2 (adjoint A x) (adjoint A y)

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
