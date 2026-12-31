import CombUnipotent.LeviExtension.WittMiddleConjugate
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.GeometricConjugationRead
import CombUnipotent.Orbit.Eigenflag.PrincipalOpen

/-! # Specialize the Witt middle conjugation identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y]

/-- Specialize the Witt middle conjugation identity. -/
theorem compact_pencil_point (hE : Isotropic Q E) (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (h : H) (v : End ℂ (middle Q E)) :
    (s.rep h.val).conj (middleLift hE v) = middleLift hE ((r h).conj v) := by
  exact witt_middle_conjugate hE (s.rep h.val) (s.compact _) (hl h.property) (r h) (hr h) v

end BMSZ.Theory.LeviExtension.CompactBase
