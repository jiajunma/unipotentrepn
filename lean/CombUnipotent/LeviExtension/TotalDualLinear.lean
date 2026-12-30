import CombUnipotent.LeviExtension.TotalDualAdd
import CombUnipotent.LeviExtension.TotalDualScalar
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Construct the required linear map by pointwise evaluation of read -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Construct the required linear map by pointwise evaluation of read. -/
theorem total_dual_linear :
    ∃ w : Dual ℂ X →ₗ[ℂ] target u c d,
      ∀ l : Dual ℂ X, totalCoefficient u c d (some l) = w l := by
  refine ⟨{ toFun := (fun l => totalCoefficient u c d (some l)), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro l m
    exact total_dual_add (u := u) (c := c) (d := d) l m
  · intro z l
    exact total_dual_scalar (u := u) (c := c) (d := d) z l
  · intro l
    rfl

end BMSZ.Theory.LeviExtension.Effective
