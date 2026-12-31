import CombUnipotent.LeviExtension.PencilOrbitFixed
import CombUnipotent.LeviExtension.PencilOrbitLeft
import CombUnipotent.LeviExtension.PencilOrbitSection
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.PencilOrbitSource
import CombUnipotent.LeviExtension.PencilOrbitTarget
import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # A compatible change of frames conjugates J to the grading -/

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

/-- A compatible change of frames conjugates J to the grading. -/
theorem pencil_orbit_matrix (hp : J ∈ Q.p)
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0))
    (hk : finrank ℂ U = finrank ℂ ↥E)
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (hg : ∀ (a b : E) (w : middle Q E), CompactBase.grading hE (H ((a, b), w)) = H ((a, -b), 0))
    (ht : ∀ (a b : E) (w : middle Q E), Q.S (H ((a, b), w)) = H ((b, a), hE.adapted.space.S w)) :
    ∃ i ∈ Q.complexK, i.conj J = CompactBase.grading hE := by
  obtain ⟨hd, hr⟩ := pencil_orbit_fixed (F := F) (D := D) (R := R) hs
  obtain ⟨g, l, hl⟩ := pencil_orbit_left D hd hk
  obtain ⟨r, hm⟩ := pencil_orbit_section (hE := hE) (F := F) (D := D) (R := R) (H := H) hk hs ht
  have hJ := pencil_orbit_source (hE := hE) (F := F) (D := D) (H := H) hj hg g l r hl
  have hS := pencil_orbit_target (hE := hE) (F := F) (D := D) (R := R) (H := H) hd hs ht g l r hl hm
  exact pencil_orbit_conjugate (F.symm.trans ((l.prodCongr r).trans H)) hp
    (CompactBase.grading_cartan hE) hJ hS

end BMSZ.Theory.LeviExtension.Effective
