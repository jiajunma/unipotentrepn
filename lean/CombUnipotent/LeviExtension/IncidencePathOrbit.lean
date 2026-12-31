import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Conjugation by a Levi element preserves middle-lift membership in Q.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G}
    {y : Module.End ℂ (middle Q E)}
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))

/-- Conjugation by a Levi element preserves middle-lift membership in Q.p. -/
theorem incidence_path_orbit {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G} {y : Module.End ℂ (middle Q E)} (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hl : H ≤ levi s E) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) (hy : y ∈ hE.adapted.space.p) (h : H) : middleLift hE ((r h).conj y) ∈ Q.p := by
  have hyQ : middleLift hE y ∈ Q.p := middle_cartan hE y hy
  have hconj := Q.conj_mem_p (s.compact h.val) hyQ
  rw [← witt_middle_conjugate hE (s.rep h.val) (s.compact _) (hl h.property) (r h) (hr h) y]
  exact hconj

end BMSZ.Theory.LeviExtension.CompactBase
