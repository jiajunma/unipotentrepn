import CombUnipotent.Orbit.Eigenflag.OrbitVelocity
import CombUnipotent.Orbit.Eigenflag.InfinitesimalFlag

/-! # Adjoint parity of the first variation of a power -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem variation_right (T A : Module.End ℂ V) (i : ℕ) :
    power_variation T A (i+1) = power_variation T A i * T + T^i * A := by
  induction i with
  | zero => simp [power_variation]
  | succ i ih =>
    conv_lhs => rw [power_variation,ih]
    conv_rhs => rw [power_variation]
    rw [pow_succ,add_mul,mul_add,mul_assoc,mul_assoc,mul_assoc,add_assoc,
      ← mul_assoc T (T^i),← pow_succ',pow_succ,mul_assoc]

omit [FiniteDimensional ℂ V] in
/-- The power and its first variation have the same adjoint sign. -/
theorem variation_adjoint (ht : T ∈ C.g) (ha : A ∈ C.g) (i : ℕ) (x y : V) :
    C.B (power_variation T A i x) y = (-1:ℂ)^i * C.B x (power_variation T A i y) := by
  induction i generalizing y with
  | zero => simp [power_variation]
  | succ i ih =>
    conv_lhs => rw [power_variation]
    conv_rhs => rw [variation_right]
    rw [LinearMap.add_apply,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      mul_apply_eq_comp,mul_apply_eq_comp,BilinForm.add_left,map_add,
      eq_neg_of_add_eq_zero_left (ha _ y),eq_neg_of_add_eq_zero_left (ht _ y),
      skew_pow ht,ih,pow_succ]
    ring

omit [FiniteDimensional ℂ V] in
theorem alternating_variation (ht : T ∈ C.g) (ha : A ∈ C.g)
    (hs : C.ε * (-1)^j = 1) (u : V) :
    C.B u (power_variation T A (j+1) u) = 0 := by
  have h := C.B_swap (power_variation T A (j+1) u) u
  rw [variation_adjoint ht ha,pow_succ,← mul_assoc,← mul_assoc,hs] at h
  linear_combination h / 2

end BMSZ.Orbit.Eigenflag
