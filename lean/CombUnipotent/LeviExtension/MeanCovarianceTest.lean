import CombUnipotent.LeviExtension.WeightedFamily

/-! # The inverse in the right covariance law -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

/-- Moving the right translate inside the mean leaves a constant
inverse operator on the left. -/
theorem mean_covariance_test {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    {H : Subgroup G} (ρ : H →* End ℂ U) (b : G → U) (g : G) (k h : H) :
    ρ h (b (g * k.val * h.val)) = ρ k⁻¹ (ρ (k*h) (b (g * (k*h).val))) := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]

end BMSZ.Theory.LeviExtension.CompactBase
