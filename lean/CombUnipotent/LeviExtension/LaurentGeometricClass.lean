import CombUnipotent.LeviExtension.RegularOperatorApply
import CombUnipotent.LeviExtension.RegularPointPost
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap

/-! # Intertwining commutes with regular operator evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {F : Type} [AddCommGroup F] [Module ℂ F]

/-- Intertwining commutes with regular operator evaluation. -/
theorem laurent_geometric_class (χ : A →ₐ[ℂ] Ω) (R : G → End ℂ F) (T : G → End ℂ M)
    (L : F →ₗ[ℂ] M) (hR : ∀ f : F, (fun g ↦ R g f) ∈ regular A F)
    (h : ∀ (g : G) (f : F), T g (L f) = L (R g f)) (z : Ω) (f : F) :
    regularOperator (regularPointMap χ M) T (z ⊗ₜ[ℂ] L f) =
      L.baseChange Ω (regularOperator (regularPointMap χ F) R (z ⊗ₜ[ℂ] f)) := by
  rw [regular_operator_apply (Ω := Ω) (regularPointMap χ M) T z (L f),
    regular_operator_apply (Ω := Ω) (regularPointMap χ F) R z f]
  have hfun : (fun g ↦ T g (L f)) = (fun g ↦ L (R g f)) := by
    funext g
    exact h g f
  rw [hfun, regular_point_post (Ω := Ω) χ L (hR f), map_smul]

end BMSZ.Theory.LeviExtension.CompactBase
