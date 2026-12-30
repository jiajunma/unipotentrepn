import CombUnipotent.LeviExtension.TotalDualAnnihilator
import CombUnipotent.LeviExtension.TotalDualLinear
import CombUnipotent.LeviExtension.MatrixChartPresentation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Extract a dual linear map with annihilator vanishing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {G S : Type} [CommRing S] [Algebra ℂ S] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Extract a dual linear map with annihilator vanishing. -/
theorem total_dual_projection
    (hu : ∀ l : Dual ℂ X, (∀ x : ↥U, l (x : X) = 0) → ∀ g : G, read l (u g) = 0) :
    ∃ w : Dual ℂ X →ₗ[ℂ] target u c d,
      (∀ l : Dual ℂ X, totalCoefficient u c d (some l) = w l) ∧
        (∀ l : Dual ℂ X, (∀ y : ↥U, l (y : X) = 0) → w l = 0) := by
  obtain ⟨w, hw⟩ := total_dual_linear u c d
  exact ⟨w, hw, (total_dual_annihilator u c d U w hw).mpr hu⟩

end BMSZ.Theory.LeviExtension.Effective
