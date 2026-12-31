import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Transport the un-conjugated incidence path point by the given group element -/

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

/-- Transport the un-conjugated incidence path point by the given group element. -/
theorem incidence_path_transport {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {xs : DualPart} {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G} {y : Module.End ℂ (middle Q E)} (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hl : H ≤ levi s E) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) (hy : y ∈ hE.adapted.space.p) (hx : HasColumns y xs) (h : H) (a : ℂ) (g : G) : incidence Q xs (finrank ℂ E) ((s.rep g).conj (a • grading hE + middleLift hE ((r h).conj y))) a (E.map (s.rep g).toLinearMap) := by
  exact incidence.transport (incidence_path_point hE s r hl hr hy hx h a) (s.compact g).1

end BMSZ.Theory.LeviExtension.CompactBase
