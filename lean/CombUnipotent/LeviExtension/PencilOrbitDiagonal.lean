import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Distribute Q.S over the decomposition and regroup additively -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Distribute Q.S over the decomposition and regroup additively. -/
theorem pencil_orbit_diagonal (F : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V) (hF : ∀ (a b : E) (w : middle Q E), F ((a, b), w) = (a : V) + ((w : V) + Q.S b)) : ∀ (a b : E) (w : middle Q E), Q.S (F ((a, b), w)) = F ((b, a), hE.adapted.space.S w) := by
  intro a b w
  have hm : (hE.adapted.space.S w : V) = Q.S (w : V) := by
    rfl
  rw [hF a b w, hF b a (hE.adapted.space.S w)]
  simp only [map_add, Q.S_sq]
  rw [hm]
  abel

end BMSZ.Theory.LeviExtension.Effective
