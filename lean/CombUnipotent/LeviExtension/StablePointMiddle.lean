import CombUnipotent.LeviExtension.StableUnitIdentity
import CombUnipotent.LeviExtension.MiddleEntryOperator

/-! # The unit scalar action has the stated grading and middle-entry form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- The unit scalar action has the stated grading and middle-entry form. -/
theorem stable_point_middle (hx : Mixed.OnSlice hE.adapted.space N) (l : Coordinate V) (x : N) : read l (unitSymbol hE s N 1) • x = l (grading hE) • x + middleEntryOperator N (l.comp (middleLift hE)) x := by
  have h := unit_action (s := s) hE hx l (1 : G) x
  have hs := stable_unit_identity hE s l
  rw [hs.1, hs.2] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
