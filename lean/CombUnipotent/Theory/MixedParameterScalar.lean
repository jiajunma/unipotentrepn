import CombUnipotent.Theory.MixedParameterDiagonal

/-! # The action of scalar matrices on a sum of real or quaternionic lines -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

/-- A scalar ring on a model line with real or quaternionic structure. -/
structure Scalar (K : Type) [DivisionRing K] {U : Type} [AddCommGroup U] [Module ℂ U]
    (J : U →ₗ⋆[ℂ] U) where
  act : K →+* Module.End ℂ U
  commutes : ∀ a, Intertwines J J (act a)
  faithful : Function.Injective act
  exhaustive : ∀ f : Module.End ℂ U, Intertwines J J f → ∃ a, act a = f


namespace Scalar
open Module LinearMap Matrix ClassicalSpace
variable {K U ι : Type} [DivisionRing K] [AddCommGroup U] [Module ℂ U] [Fintype ι] [DecidableEq ι]
  {J : U →ₗ⋆[ℂ] U} (d : Scalar K J)


def space (ι : Type) (J : U →ₗ⋆[ℂ] U) : (ι → U) →ₗ⋆[ℂ] ι → U where
  toFun x i := J (x i)
  map_add' x y := funext fun i ↦ map_add J (x i) (y i)
  map_smul' a x := funext fun i ↦ map_smulₛₗ J a (x i)

omit [Fintype ι] [DecidableEq ι] in
theorem square {q : Bool} (h : JSquare q J) : JSquare q (space ι J) :=
  fun x ↦ funext fun i ↦ h (x i)

def matrix (A : Matrix ι ι K) : Module.End ℂ (ι → U) where
  toFun x i := ∑ j, d.act (A i j) (x j)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a x := by
    ext i
    simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Finset.smul_sum]

omit [DecidableEq ι] in
theorem apply (A : Matrix ι ι K) (x : ι → U) (i : ι) :
    d.matrix A x i = ∑ j, d.act (A i j) (x j) := rfl

theorem one : d.matrix (1 : Matrix ι ι K) = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hn
    rw [Matrix.one_apply,ite_eq_right (Ne.symm hn),map_zero]
    rfl
  · simp

omit [DecidableEq ι] in
theorem mul (A B : Matrix ι ι K) (x : ι → U) :
    d.matrix (A*B) x = d.matrix A (d.matrix B x) := by
  funext i
  simp only [apply,Matrix.mul_apply,map_sum,map_mul,LinearMap.sum_apply,mul_apply_eq_comp]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem intertwines (A : Matrix ι ι K) : Intertwines (space ι J) (space ι J) (d.matrix A) := by
  intro x
  funext i
  change J (d.matrix A x i) = d.matrix A (space ι J x) i
  rw [apply,map_sum,apply]
  exact Finset.sum_congr rfl (fun j _ ↦ d.commutes (A i j) (x j))

end Scalar

end BMSZ.Theory.MixedParameter
