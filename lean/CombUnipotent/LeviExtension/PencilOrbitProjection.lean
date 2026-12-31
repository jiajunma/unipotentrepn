import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Coordinates and block grading give both required identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Coordinates and block grading give both required identities. -/
theorem pencil_orbit_projection
    (r : ↥E ≃ₗ[ℂ] ↥(opposite Q E))
    (hr : ∀ b : E, (r b : V) = Q.S b)
    (F : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V)
    (hF : ∀ (a b : E) (w : middle Q E), F ((a, b), w) = hE.coordinates (a, w, r b)) :
    (∀ (a b : E) (w : middle Q E), F ((a, b), w) = (a : V) + ((w : V) + Q.S b)) ∧
      ∀ (a b : E) (w : middle Q E),
        CompactBase.grading hE (F ((a, b), w)) = F ((a, -b), 0) := by
  constructor
  · intro a b w
    rw [hF a b w, coordinates_apply hE (a, w, r b), hr b]
  · intro a b w
    rw [hF a b w, CompactBase.grading_blocks hE (a, w, r b),
      hF a (-b) (0 : middle Q E), map_neg]

end BMSZ.Theory.LeviExtension.Effective
