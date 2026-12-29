import CombUnipotent.Orbit.Eigenflag.TangentGraph
import CombUnipotent.Orbit.Eigenflag.SkewFrame

/-! # Recovering the skew infinitesimal change of basis -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem commutator_power (T D : Module.End ℂ V) (i : ℕ) :
    power_variation T (D*T - T*D) i = D*T^i - T^i*D := by
  induction i with
  | zero => simp [power_variation]
  | succ i ih =>
    rw [power_variation,ih,pow_succ',sub_mul,mul_sub,
      mul_assoc D,mul_assoc T,mul_assoc T,sub_add_sub_cancel]

theorem commutator_velocity (T D : Module.End ℂ V) : rank_velocity T (D*T - T*D) := by
  intro i
  rw [commutator_power,powerRank,minor_equations_iff]
  intro x hx
  exact ⟨-D x,by rw [map_neg,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    hx,map_zero,zero_sub]⟩

/-- Adjoint projection to the isometry Lie algebra preserves
the prescribed skew commutator. -/
theorem skew_velocity (ht : T ∈ C.g) (ha : A ∈ C.g) (h : A = D*T - T*D) :
    ∃ E ∈ C.g, A = E*T - T*E := by
  let F := C.bilAdjoint C D
  have hf : F*T - T*F = -A := by
    ext x
    apply C.form_ext_right
    intro y
    change C.B y (F (T x) - T (F x)) = C.B y (-(A x))
    rw [map_sub,map_neg,eq_neg_of_add_eq_zero_right (ht y (F x))]
    unfold F
    rw [C.bilAdjoint_spec,C.bilAdjoint_spec]
    rw [← eq_neg_of_add_eq_zero_left (ha y x),h,LinearMap.sub_apply,
      mul_apply_eq_comp,mul_apply_eq_comp,BilinForm.sub_left,
      eq_neg_of_add_eq_zero_left (ht (D y) x)]
    abel
  let E := (2:ℂ)⁻¹ • (D - F)
  refine ⟨E,?_,?_⟩
  · intro x y
    dsimp only [E,F,LinearMap.smul_apply,LinearMap.sub_apply]
    rw [BilinForm.smul_left,BilinForm.smul_right,BilinForm.sub_left,map_sub,
      adjoint_left,C.bilAdjoint_spec,← mul_add]
    ring
  · rw [show E = (2:ℂ)⁻¹ • (D - F) from rfl,smul_mul_assoc,mul_smul_comm,← smul_sub,
      sub_mul,mul_sub,sub_sub_sub_comm,← h,hf,sub_neg_eq_add,← two_smul ℂ,
      inv_smul_smul₀ two_ne_zero]

end BMSZ.Orbit.Eigenflag
