import CombUnipotent.Orbit.Eigenflag.VariationForm
import CombUnipotent.Orbit.Eigenflag.TangentSpace
import CombUnipotent.Orbit.Eigenflag.SkewVelocity

/-! # A normal functional defined by pairing the first variation of a power -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

omit [FiniteDimensional ℂ V] in
theorem power_variation_sub (T H F : Module.End ℂ V) (j : ℕ) :
    power_variation T (H - F) j = power_variation T H j - power_variation T F j := by
  induction j with
  | zero => simp [power_variation]
  | succ j ih =>
    rw [power_variation,power_variation,power_variation,ih,sub_mul,mul_sub]
    abel

omit [FiniteDimensional ℂ V] in
/-- Pairing with two kernel vectors annihilates conjugation
velocities, without a nilpotence hypothesis. -/
theorem orbit_power_pairing (ht : T ∈ C.g) (hx : (T^j) x = 0) (hy : (T^j) y = 0)
    (hh : H ∈ orbit_directions C T) : C.B (power_variation T H j x) y = 0 := by
  obtain ⟨D,_,rfl⟩ := mem_directions.mp hh
  change C.B (power_variation T (D*T - T*D) j x) y = 0
  rw [commutator_power,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    hx,map_zero,zero_sub,map_neg,LinearMap.neg_apply,skew_pow ht,hy,map_zero,mul_zero,neg_zero]

omit [FiniteDimensional ℂ V] in
theorem orbit_difference_pairing (ht : T ∈ C.g) (hx : (T^j) x = 0) (hy : (T^j) y = 0)
    (hh : H - F ∈ orbit_directions C T) :
    C.B (power_variation T H j x) y = C.B (power_variation T F j x) y := by
  have h := orbit_power_pairing ht hx hy hh
  rw [power_variation_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,sub_eq_zero] at h
  exact h

end BMSZ.Orbit.Eigenflag
