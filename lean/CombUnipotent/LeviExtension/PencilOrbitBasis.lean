import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Construct the basis from the coordinate equivalence and Q.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Construct the basis from the coordinate equivalence and Q.S. -/
theorem pencil_orbit_basis :
    ∃ F : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V,
      (∀ (a b : E) (w : middle Q E),
          CompactBase.grading hE (F ((a, b), w)) = F ((a, -b), 0)) ∧
        ∀ (a b : E) (w : middle Q E),
          Q.S (F ((a, b), w)) = F ((b, a), hE.adapted.space.S w) := by
  obtain ⟨r, hr⟩ := pencil_orbit_pair (Q := Q) (E := E)
  obtain ⟨F, hF⟩ := pencil_orbit_embedding (hE := hE) r
  have hproj := pencil_orbit_projection (hE := hE) r hr F hF
  exact ⟨F, hproj.2, pencil_orbit_diagonal (hE := hE) F hproj.1⟩

end BMSZ.Theory.LeviExtension.Effective
