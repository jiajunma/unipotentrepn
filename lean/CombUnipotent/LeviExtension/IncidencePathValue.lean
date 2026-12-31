import CombUnipotent.LeviExtension.IncidencePathCentral
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Conjugation preserves the path value in Q.p -/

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

/-- Conjugation preserves the path value in Q.p. -/
theorem incidence_path_value (hl : H ≤ levi s E)
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hy : y ∈ hE.adapted.space.p)
    (h : H) (a : ℂ) (g : G) :
    (s.rep g).conj (a • grading hE + middleLift hE ((r h).conj y)) ∈ Q.p := by
  apply Q.conj_mem_p (s.compact g)
  exact incidence_path_central hE s r hl hr hy h a

end BMSZ.Theory.LeviExtension.CompactBase
