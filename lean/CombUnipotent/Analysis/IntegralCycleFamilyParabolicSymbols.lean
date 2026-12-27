import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionComparison

/-! # Finite polynomial coordinates for linearly labelled symbols -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak
open MvPolynomial

variable {V M ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Fintype ι] (b : Basis ι ℂ (Module.End ℂ V))

def expansion : Poly V →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun a : Coordinate V ↦ ∑ i, C (a (b i)) * X i)

theorem expansion_eval (p : Poly V) (z : ι → ℂ) :
    aeval z (expansion b p) = ev (∑ i, z i • b i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expansion,ev]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p a hp =>
    rw [map_mul,map_mul,hp,map_mul]
    congr 1
    simp only [expansion,aeval_X,map_sum,map_mul,aeval_C,ev,eval_X,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- A coordinate acting linearly in its label factors through the
ordinary polynomial ring on any finite system of matrix coordinates. -/
theorem expansion_action (A : Coordinate V →ₗ[ℂ] Module.End ℂ M)
    (ha : ∀ a (x : M), X (R := ℂ) a • x = A a x)
    (p : Poly V) (x : M) :
    rename b.coord (expansion b p) • x = p • x := by
  have h (a : Coordinate V) (x : M) :
      rename b.coord (expansion b (X a)) • x = X (R := ℂ) a • x := by
    simp only [expansion,aeval_X,map_sum,map_mul,rename_C,rename_X,Finset.sum_smul,
      mul_smul,ha]
    simp only [← algebraMap_eq,IsScalarTower.algebraMap_smul]
    have he := congrArg (fun l ↦ A l x) (b.sum_dual_apply_smul_coord a)
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using he
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => simp [expansion]
  | add p q hp hq => rw [map_add,map_add,add_smul,hp,hq,add_smul]
  | mul_X p a hp => rw [map_mul,map_mul,mul_smul,hp,h,mul_smul]

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
