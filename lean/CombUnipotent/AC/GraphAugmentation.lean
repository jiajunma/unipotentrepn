import CombUnipotent.AC.GraphOperators
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Evaluation modulo the graph differences -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k] (M : Type) [AddCommGroup M] [Module k M]
  [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

/-- Evaluate the source coordinates on the coefficient module. -/
def augment : (MvPolynomial ι k) ⊗[k] M →ₗ[(MvPolynomial ι k)] M :=
  (LinearMap.id : M →ₗ[k] M).liftBaseChange (MvPolynomial ι k)

theorem augment_tmul (r : (MvPolynomial ι k)) (m : M) :
    augment k ι M (r ⊗ₜ[k] m) = r • m := rfl

theorem augment_onto : Function.Surjective (augment k ι M) :=
  fun m ↦ ⟨(1 : (MvPolynomial ι k)) ⊗ₜ[k] m,one_smul _ m⟩

theorem augment_step (i : ι) (u : (MvPolynomial ι k) ⊗[k] M) :
    augment k ι M (step k ι (MvPolynomial ι k) M i u) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul r m =>
    rw [step_tmul,map_sub,augment_tmul,augment_tmul,smul_eq_mul,mul_smul,
      smul_comm,sub_self]

variable {W : Type} [AddCommGroup W] [Module (MvPolynomial ι k) W]
  (f : (MvPolynomial ι k) ⊗[k] M →ₗ[(MvPolynomial ι k)] W)

/-- Move all variables to the second factor, including scalar constants. -/
theorem reduce_tmul (hf : ∀ i u, f (step k ι (MvPolynomial ι k) M i u) = 0)
    (p : (MvPolynomial ι k)) (m : M) : f (p ⊗ₜ[k] m) = f (1 ⊗ₜ[k] (p • m)) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    change f (algebraMap k (MvPolynomial ι k) a ⊗ₜ[k] m) =
      f (1 ⊗ₜ[k] (algebraMap k (MvPolynomial ι k) a • m))
    rw [IsScalarTower.algebraMap_smul,← TensorProduct.smul_tmul,
      Algebra.smul_def,mul_one]
  | add p r hp hr =>
    rw [add_tmul,add_smul,tmul_add,map_add,map_add,hp,hr]
  | mul_X p i hp =>
    have e := hf i (p ⊗ₜ[k] m)
    rw [step_tmul,smul_eq_mul,mul_comm,map_sub,sub_eq_zero] at e
    rw [← e,hp,mul_smul]

theorem augment_exact :
    Function.Exact (first (step k ι (MvPolynomial ι k) M)) (augment k ι M) := by
  let D := step k ι (MvPolynomial ι k) M
  let s := LinearMap.range (first D)
  have hq : ∀ i u, s.mkQ (D i u) = 0 := by
    intro i u
    exact (Submodule.Quotient.mk_eq_zero s).mpr ⟨_,first_single D i u⟩
  intro v
  constructor
  · intro hv
    have eq : s.mkQ v = s.mkQ (1 ⊗ₜ[k] augment k ι M v) := by
      clear hv
      induction v using TensorProduct.induction_on with
      | zero => rw [map_zero (augment k ι M),tmul_zero]
      | add _ _ ha hb => rw [map_add,map_add,tmul_add,map_add,ha,hb]
      | tmul p m => exact reduce_tmul k ι M s.mkQ hq p m
    rw [hv,tmul_zero,map_zero] at eq
    exact (Submodule.Quotient.mk_eq_zero s).mp eq
  · rintro ⟨z,rfl⟩
    induction z using Finsupp.induction_linear with
    | zero => rw [map_zero,map_zero]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb,zero_add]
    | single i u => rw [first_single,augment_step]

end BMSZ.AC.Graph
