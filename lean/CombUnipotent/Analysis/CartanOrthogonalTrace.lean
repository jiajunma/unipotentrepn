import CombUnipotent.Analysis.CartanLieFormula

/-! # The normalized Hilbert--Schmidt pairing on the real Lie algebra -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}


open LinearMap

def mass (R : Signature) : ℝ := 2 * R.copies

theorem mass_pos (R : Signature) : 0 < mass R := by
  cases h : R.kind <;> norm_num [mass,Signature.copies,h]

def hs (C : ClassicalSpace V) (R : Signature) : LinearMap.BilinForm ℝ (Module.End ℂ V) :=
  LinearMap.mk₂ ℝ (fun X Y : Module.End ℂ V ↦ -(trace ℂ V (C.theta X * Y)).re / mass R)
    (fun X Y Z ↦ by simp [add_mul,add_div,add_comm])
    (fun a X Y ↦ by
      rw [LinearMap.map_smul_of_tower,smul_mul_assoc,LinearMap.map_smul_of_tower,
        Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul]
      ring)
    (fun X Y Z ↦ by simp [mul_add,add_div,add_comm])
    (fun a X Y ↦ by
      rw [mul_smul_comm,LinearMap.map_smul_of_tower,Complex.real_smul,Complex.re_ofReal_mul,
        smul_eq_mul]
      ring)

theorem hs_apply (X Y : Module.End ℂ V) :
    hs C R X Y = -(trace ℂ V (C.theta X * Y)).re / mass R := rfl

theorem hs_pos [FiniteDimensional ℂ V] (R : Signature) (h : A ∈ real C) (hne : A ≠ 0) : 0 < hs C R A A := by
  have hp := C.trace_cartan_neg h.1 hne
  rw [(C.sigma_eq_iff _).mpr h.2] at hp
  exact div_pos (neg_pos.mpr hp) (mass_pos R)

theorem hs_symm (X Y : Module.End ℂ V) : hs C R X Y = hs C R Y X := by
  rw [hs_apply,hs_apply,← C.trace_theta (C.theta X * Y),C.theta_mul,C.theta_sq,trace_mul_comm]

theorem hs_theta (X Y : Module.End ℂ V) : hs C R (C.theta X) (C.theta Y) = hs C R X Y := by
  rw [hs_apply,hs_apply,← C.theta_mul,C.trace_theta]

theorem hs_conj {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G) (k : M.compact)
    (X Y : Module.End ℂ V) :
    hs C R (op M (k:G)⁻¹ * X * op M k) (op M (k:G)⁻¹ * Y * op M k) = hs C R X Y := by
  have h (u : M.compact) : C.theta (op M u) = op M u :=
    (theta_eq _).mpr ((M.mem_compact u).mp u.property).2
  have hi : C.theta (op M (k:G)⁻¹) = op M (k:G)⁻¹ := h k⁻¹
  rw [hs_apply,hs_apply,C.theta_mul,C.theta_mul,h k,hi]
  have he : op M k * op M (k:G)⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← mul_assoc,← mul_assoc,mul_assoc (_ * _) (op M k),he,mul_one,
    trace_mul_comm,← mul_assoc (op M k),← mul_assoc (op M k),he,one_mul]

end BMSZ.Analysis.Polar.Lie
