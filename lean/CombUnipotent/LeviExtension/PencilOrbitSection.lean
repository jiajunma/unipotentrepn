import CombUnipotent.LeviExtension.PencilOrbitFixed
import CombUnipotent.LeviExtension.PencilOrbitEntry
import CombUnipotent.LeviExtension.PencilOrbitDimension
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The frame compatibility gives the involution and fixed-entry hypotheses needed for the dimension lemma -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (H : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V)

/-- The frame compatibility gives the involution and fixed-entry hypotheses needed for the dimension lemma. -/
theorem pencil_orbit_section
    (hk : finrank ℂ U = finrank ℂ ↥E)
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (ht : ∀ (a b : E) (w : middle Q E), Q.S (H ((a, b), w)) = H ((b, a), hE.adapted.space.S w)) :
    ∃ r : W ≃ₗ[ℂ] ↥(middle Q E), ∀ w, hE.adapted.space.S (r w) = r (R w) := by
  obtain ⟨hd, hr⟩ := pencil_orbit_fixed (F := F) (D := D) (R := R) hs
  let c := F.trans H.symm
  have hf := pencil_orbit_entry (hE := hE) (F := F) (D := D) (R := R) (H := H) hs ht
  exact pencil_orbit_dimension (D := D) (R := R) (S := hE.adapted.space.S) hd hk c hf hr hE.adapted.space.S_sq

end BMSZ.Theory.LeviExtension.Effective
