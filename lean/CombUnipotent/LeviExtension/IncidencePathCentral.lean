import CombUnipotent.LeviExtension.IncidencePathOrbit
import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # The Cartan scalar multiple and the lifted conjugate belong to Q.p -/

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

/-- The Cartan scalar multiple and the lifted conjugate belong to Q.p. -/
theorem incidence_path_central {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {G : Type} [Group G] (s : Cover G Q) {H : Subgroup G} {y : Module.End ℂ (middle Q E)} (r : H → (middle Q E ≃ₗ[ℂ] middle Q E)) (hl : H ≤ levi s E) (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x) (hy : y ∈ hE.adapted.space.p) (h : H) (a : ℂ) : a • grading hE + middleLift hE ((r h).conj y) ∈ Q.p := by
  have hm : middleLift hE ((r h).conj y) ∈ Q.p :=
    incidence_path_orbit hE s r hl hr hy h
  have hgr : grading hE ∈ Q.p := by
    simpa using grading_cartan hE
  exact Q.p.add_mem (Q.p.smul_mem a hgr) hm

end BMSZ.Theory.LeviExtension.CompactBase
