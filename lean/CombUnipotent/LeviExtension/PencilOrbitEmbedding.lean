import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Rearrange the product factors and compose with the coordinate equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Rearrange the product factors and compose with the coordinate equivalence. -/
theorem pencil_orbit_embedding (r : ↥E ≃ₗ[ℂ] ↥(opposite Q E)) :
    ∃ F : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V,
      ∀ (a b : E) (w : middle Q E), F ((a, b), w) = hE.coordinates (a, w, r b) := by
  let P : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ]
      (↥E × ↥(middle Q E) × ↥(opposite Q E)) :=
    { toFun := fun x => (x.1.1, x.2, r x.1.2)
      invFun := fun y => ((y.1, r.symm y.2.2), y.2.1)
      left_inv := by
        intro x
        simp
      right_inv := by
        intro y
        simp
      map_add' := by
        intro x y
        simp
      map_smul' := by
        intro c x
        simp }
  refine ⟨P.trans hE.coordinates, ?_⟩
  intro a b w
  rfl

end BMSZ.Theory.LeviExtension.Effective
