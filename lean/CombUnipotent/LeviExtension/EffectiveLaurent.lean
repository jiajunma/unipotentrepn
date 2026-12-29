import CombUnipotent.LeviExtension.EffectiveQuotient
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The punctured coefficient line over the effective ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open LaurentPolynomial

variable (P N : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup N] [Module P N]

abbrev punctured := LaurentPolynomial (coeff P N)

def extension : P →ₐ[ℂ] punctured P N :=
  (IsScalarTower.toAlgHom ℂ (coeff P N) (punctured P N)).comp (projection P N)

theorem extension_apply (p : P) : extension P N p = C (projection P N p) := rfl

theorem extension_zero (p : P) (h : p ∈ Module.annihilator P N) :
    extension P N p = 0 := by rw [extension_apply,projection_zero P N p h,map_zero]

omit [Algebra ℂ P] in
theorem parameter_unit : (T (-1) : punctured P N) * T 1 = 1 := by
  rw [← T_add,neg_add_cancel,T_zero]

theorem punctured_generated :
    Algebra.adjoin ℂ (Set.range (extension P N) ∪ {T 1,T (-1)}) = ⊤ := by
  let B := Algebra.adjoin ℂ (Set.range (extension P N) ∪ {T 1,T (-1)})
  have hp : T 1 ∈ B := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hm : T (-1) ∈ B := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  apply top_unique
  intro z hz
  clear hz
  change z ∈ B
  induction z using LaurentPolynomial.induction_on with
  | h_C a =>
    obtain ⟨p,rfl⟩ := projection_onto P N a
    exact Algebra.subset_adjoin (Or.inl (Set.mem_range_self p))
  | h_add h k => exact B.add_mem h k
  | h_C_mul_T n a h =>
    rw [T_add,← mul_assoc]
    exact B.mul_mem h hp
  | h_C_mul_T_Z n a h =>
    rw [sub_eq_add_neg,T_add,← mul_assoc]
    exact B.mul_mem h hm

omit [Algebra ℂ P] in
theorem punctured_finite [Module.Finite P N] :
    letI := coeffModule P N
    Module.Finite (punctured P N) (punctured P N ⊗[coeff P N] N) := by
  let := coeffModule P N
  have := coeff_finite P N
  infer_instance

end BMSZ.Theory.LeviExtension.Effective
