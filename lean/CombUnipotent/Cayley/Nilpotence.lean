import CombUnipotent.Cayley.Change
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Nilpotence of finite-dimensional weight operators and conjugacy in (9.2) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {H E F : Module.End ℂ V} {z : ℂ}

theorem weight_pow (h : H*E - E*H = z • E) (n : ℕ) :
    H*E^n - E^n*H = ((n:ℂ)*z) • E^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (H*E^n - E^n*H)*E + E^n*(H*E - E*H) := by
        rw [pow_succ,sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
        abel
      _ = _ := by
        rw [ih,h,smul_mul_assoc,mul_smul_comm,← add_smul,pow_succ,Nat.cast_succ,add_mul,one_mul]

theorem weight_nilpotent [FiniteDimensional ℂ V] (h : H*E - E*H = z • E) (hz : z ≠ 0) :
    IsNilpotent E := by
  let A : Module.End ℂ (Module.End ℂ V) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H
  have hi : Function.Injective (fun n : ℕ ↦ (n:ℂ)*z) :=
    fun _ _ he ↦ Nat.cast_injective (mul_right_cancel₀ hz he)
  by_contra he
  apply Set.infinite_range_of_injective hi
  apply A.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  exact hasEigenvalue_of_hasEigenvector (x := E^n)
    ⟨mem_eigenspace_iff.mpr (weight_pow h n),fun hn ↦ he ⟨n,hn⟩⟩

theorem change_conj (hef : E*F - F*E = H) (hhf : H*F - F*H = -(2:ℂ) • F)
    (hF : IsNilpotent F) : (change F hF).conj (imaginary E) = odd H E F := by
  ext x
  rw [LinearEquiv.conj_apply_apply,← intertwine hef hhf,LinearEquiv.apply_symm_apply]

end BMSZ.Cayley
