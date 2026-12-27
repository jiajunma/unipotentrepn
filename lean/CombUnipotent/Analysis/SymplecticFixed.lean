import CombUnipotent.Analysis.SymplecticAction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The real space of fixed vectors of a symplectic classical space -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
namespace Fixed
open scoped ComplexConjugate
open Complex

def space (C : ClassicalSpace V) : Submodule ℝ V where
  carrier := {x | C.J x = x}
  add_mem' {x y} hx hy := by change C.J (x+y) = x+y; rw [map_add,hx,hy]
  zero_mem' := map_zero _
  smul_mem' r x hx := by
    change C.J (r • x) = r • x
    rw [← coe_smul,map_smulₛₗ,conj_ofReal,hx]

def sum (C : ClassicalSpace V) : space C × space C →ₗ[ℝ] V where
  toFun p := (p.1 : V) + I • (p.2 : V)
  map_add' p q := by simp; abel
  map_smul' a p := by simp [smul_add,smul_comm I a]

theorem vanishing (x y : space C) (h : (x : V) + I • (y : V) = 0) :
    (x,y) = (0 : space C × space C) := by
  have h₁ := congrArg C.J h
  rw [map_add,map_smulₛₗ,x.property,y.property,conj_I,neg_smul,map_zero] at h₁
  have hy : (y : V) = 0 := by
    have e : (2 * I) • (y : V) = 0 := by
      rw [mul_smul,two_smul]
      calc
        _ = ((x : V) + I • (y : V)) - (x + -(I • (y : V))) := by abel
        _ = 0 := by rw [h,h₁,sub_zero]
    exact (smul_eq_zero.mp e).resolve_left (by simp)
  exact Prod.ext (Subtype.ext (by simpa [hy] using h)) (Subtype.ext hy)

theorem injective : Function.Injective (sum C) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  exact vanishing x y h

theorem onto (hC : C.ε * C.d = 1) : Function.Surjective (sum C) := by
  intro v
  have hs : C.J (C.J v) = v := by rw [C.J_sq,hC,one_smul]
  have ht : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  have he : (2:ℂ)⁻¹ • (v + C.J v) ∈ space C := by
    change C.J _ = _
    rw [map_smulₛₗ,map_add,hs,add_comm,map_inv₀,ht]
  have ho : (-I / 2) • (v - C.J v) ∈ space C := by
    change C.J _ = _
    rw [map_smulₛₗ,map_sub,hs,← neg_sub v,map_div₀,map_neg,conj_I,ht,neg_neg,smul_neg,neg_div,neg_smul]
  refine ⟨(⟨_,he⟩,⟨_,ho⟩),?_⟩
  change (2:ℂ)⁻¹ • (v + C.J v) + I • ((-I / 2) • (v - C.J v)) = v
  rw [smul_smul,show I * (-I / 2) = (2:ℂ)⁻¹ by rw [← mul_div_assoc,mul_neg,I_mul_I]; ring]
  module

theorem rank [FiniteDimensional ℂ V] (hC : C.ε * C.d = 1) :
    finrank ℝ (space C) = finrank ℂ V := by
  have e := (LinearEquiv.ofBijective (sum C) ⟨injective,onto hC⟩).finrank_eq
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ V,finrank_real_complex] at e
  omega

end Fixed
end BMSZ.Analysis.Symplectic
