import CombUnipotent.Analysis.CartanOrthogonalTrace

/-! # Self-adjoint action of the split torus on the Lie algebra -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}



open LinearMap

theorem hs_bracket (H : Seed C R) (t) (X Y : Module.End ℂ V) :
    hs C R (bracket H t X) Y = hs C R X (bracket H t Y) := by
  change hs C R (X * gen H t - gen H t * X) Y = hs C R X (Y * gen H t - gen H t * Y)
  rw [hs_apply,hs_apply,map_sub,C.theta_mul,C.theta_mul,gen_theta,
    mul_neg,neg_mul,neg_sub_neg,sub_mul,mul_sub,mul_assoc,mul_assoc, map_sub, map_sub,
    trace_mul_comm]
  simp only [mul_assoc]

theorem hs_weight {X Y : Module.End ℂ V} {ψ : Coord R.rank → ℝ}
    (hx : Acts H χ X) (hy : Acts H ψ Y) (hne : χ ≠ ψ) : hs C R X Y = 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  have h := hs_bracket H t X Y
  rw [hx.bracket_eq,hy.bracket_eq,show (χ t : ℂ) • X = χ t • X from
       IsScalarTower.algebraMap_smul ℂ (χ t) X,show (ψ t : ℂ) • Y = ψ t • Y from
       IsScalarTower.algebraMap_smul ℂ (ψ t) Y,map_smul,LinearMap.smul_apply,map_smul,
       smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (show (χ t - ψ t) * hs C R X Y = 0 by rw [sub_mul,h,sub_self])).resolve_left
    (sub_ne_zero.mpr ht)

theorem hs_parity {X Y : Module.End ℂ V} (hx : C.theta X = X) (hy : C.theta Y = -Y) :
    hs C R X Y = 0 := by
  have h := hs_theta (C := C) (R := R) X Y
  rw [hx,hy,map_neg] at h
  linarith

end BMSZ.Analysis.Polar.Lie
