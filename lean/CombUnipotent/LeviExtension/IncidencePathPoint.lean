import CombUnipotent.LeviExtension.IncidencePathClass
import CombUnipotent.LeviExtension.IncidencePathTime
import CombUnipotent.LeviExtension.IncidencePathLift
import CombUnipotent.LeviExtension.IncidencePathCentral
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Apply the incidence path class criterion to the conjugated middle element -/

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

/-- Apply the incidence path class criterion to the conjugated middle element. -/
theorem incidence_path_point {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {xs : DualPart} {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G} {y : Module.End ℂ (middle Q E)} (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hl : H ≤ levi s E) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) (hy : y ∈ hE.adapted.space.p) (hx : HasColumns y xs) (h : H) (a : ℂ) : incidence Q xs (finrank ℂ E) (a • grading hE + middleLift hE ((r h).conj y)) a E := by
  have ha : a • grading hE + middleLift hE ((r h).conj y) ∈ Q.g :=
    (incidence_path_central hE s r hl hr hy h a).1
  have hleft := incidence_path_time hE a ((r h).conj y)
  have hmid := incidence_path_lift hE a ((r h).conj y)
  have hcol := hx.conj (r h)
  exact incidence_path_class hE ha hleft hmid hcol

end BMSZ.Theory.LeviExtension.CompactBase
