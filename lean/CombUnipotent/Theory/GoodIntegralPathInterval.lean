import CombUnipotent.Theory.GoodIntegralPathTests

/-! # A primitive as a continuous path of compact-interval functionals -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

def clamp : ℝ → ↥Segment := Set.projIcc _ _ (by norm_num)

theorem clamp_continuous : Continuous clamp := continuous_projIcc

def primitive (t : ℝ) : Test :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ s in (0 : ℝ)..t, (f : C(↥Segment,ℂ)) (clamp s)
      map_add' := fun f g ↦ intervalIntegral.integral_add
        ((f.continuous.comp clamp_continuous).intervalIntegrable _ _)
        ((g.continuous.comp clamp_continuous).intervalIntegrable _ _)
      map_smul' := fun c f ↦ intervalIntegral.integral_smul c (fun s ↦ f (clamp s)) }
    |t| (fun f ↦ by
      change ‖∫ s in (0 : ℝ)..t, f (clamp s)‖ ≤ _
      rw [mul_comm]
      simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (f := fun s ↦ f (clamp s))
        (fun _ _ ↦ f.norm_coe_le_norm _))

theorem primitive_apply (t : ℝ) (f : C(↥Segment,ℂ)) :
    primitive t f = ∫ s in (0 : ℝ)..t, f (clamp s) := rfl

theorem primitive_zero : Tendsto primitive (𝓝 0) (𝓝 0) := by
  refine (tendsto_zero_iff_norm_tendsto_zero (f := primitive) (a := 𝓝 0)).mpr ?_
  refine squeeze_zero (fun t ↦ norm_nonneg (primitive t)) ?_
    (continuous_abs.tendsto' 0 0 abs_zero)
  intro t
  refine ContinuousLinearMap.opNorm_le_bound (primitive t) (abs_nonneg _) (fun f ↦ ?_)
  rw [primitive_apply,mul_comm]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun s ↦ f (clamp s)) (fun _ _ ↦ f.norm_coe_le_norm _)

end Directional

end BMSZ.Theory.GoodIntegral
