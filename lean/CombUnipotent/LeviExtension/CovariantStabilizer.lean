import CombUnipotent.LeviExtension.LeftTranslateRegular
import CombUnipotent.LeviExtension.CovariantModule

/-! # Transport of evaluations under left translation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Evaluation of the translated section at any point and the action of
the conjugate stabilizer on that value. -/
theorem covariant_stabilizer (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (ρ : H →* End ℂ U) {x : G → U}
    (hx : x ∈ covariantModule hE hl (fun h ↦ ρ h⁻¹)) (g k : G) :
    (fun z ↦ x (k⁻¹ * z)) ∈ covariantModule hE hl (fun h ↦ ρ h⁻¹) ∧
      ∀ h : H, x ((g * h.val * g⁻¹)⁻¹ * g) = ρ h (x g) := by
  refine ⟨⟨left_translate_regular hs _ hx.1, fun z h ↦ ?_⟩, fun h ↦ ?_⟩
  · change x (k⁻¹ * (z * h.val)) = ρ h⁻¹ (x (k⁻¹ * z))
    rw [← mul_assoc]
    exact hx.2 _ _
  · rw [mul_inv_rev, inv_inv, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    have he := hx.2 g h⁻¹
    change x (g * (h.val)⁻¹) = ρ (h⁻¹)⁻¹ (x g) at he
    rw [inv_inv] at he
    exact he

end BMSZ.Theory.LeviExtension.CompactBase
