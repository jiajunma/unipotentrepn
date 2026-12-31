import CombUnipotent.LeviExtension.PencilOrbitSplit
import CombUnipotent.LeviExtension.PencilOrbitClosed
import CombUnipotent.LeviExtension.WittMiddle

/-! # Conjugation gives the membership and annihilation conditions required by the pencil witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}

/-- Conjugation gives the membership and annihilation conditions required by the pencil witness. -/
theorem pencil_orbit_limit
    (hx : X ∈ Q.p) (hJ : J ∈ Q.p) (hl : l ∈ Q.complexK)
    (he : l.conj J = grading hE)
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0))
    (h : ∀ a b w, X (F ((a, b), w)) = F ((a, -b), N w)) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ middleLift hE y = l.conj (X - J) := by
  obtain ⟨h₁, h₂⟩ := pencil_orbit_split hE F 0 0 l N h hj
  exact pencil_orbit_closed hE l hl (Q.p.sub_mem hx hJ) he h₁ h₂

end BMSZ.Theory.LeviExtension.Effective
