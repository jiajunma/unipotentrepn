import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.LaurentSectionValue

/-! # Assemble functions from a finite family of Laurent coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Assemble functions from a finite family of Laurent coefficients. -/
def laurentSectionWrite (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (F : Submodule A (G → U)) :
    (ℤ →₀ ↥F) →ₗ[ℂ] (G → W) :=
  Finsupp.lsum ℂ fun i : ℤ ↦
    { toFun := fun f g ↦ e.symm (Finsupp.single i (f.val g))
      map_add' := fun _ _ ↦ by
        funext g
        exact (congrArg e.symm (Finsupp.single_add i _ _)).trans (map_add _ _ _)
      map_smul' := fun c f ↦ by
        funext g
        change e.symm (Finsupp.single i (c • f.val g)) = c • e.symm (Finsupp.single i (f.val g))
        rw [← Finsupp.smul_single, map_smul] }

end BMSZ.Theory.LeviExtension.Effective
