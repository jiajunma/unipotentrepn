import CombUnipotent.LeviExtension.SectionCoefficientApply
import CombUnipotent.LeviExtension.LaurentOrbitOperatorValue
import CombUnipotent.LeviExtension.LaurentMiddleOperator

/-! # Evaluate the middle Laurent operator at a point -/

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
open LaurentPolynomial

/-- Evaluate the middle Laurent operator at a point. -/
theorem laurent_middle_operator_value
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
    (l : Coordinate V) (f : ↥F) (g : G) :
    ((laurentMiddleOperator hE s hs F hu l) f).val g =
      read l (unitSymbol hE s N g) • f.val g -
        l ((s.rep g).conj (grading hE)) • f.val g := by
  have hLg :
      (sectionCoefficientAction (unitSymbol hE s N) 1 1 F hu (some l) f).val g =
        (totalCoefficient (unitSymbol hE s N) 1 1 (some l)).val g • f.val g := by
    simpa using congrFun
      (section_coefficient_apply (unitSymbol hE s N) 1 1 F hu (some l) f) g
  have hA := laurent_orbit_operator_value hE s F hs l f g
  change
    (sectionCoefficientAction (unitSymbol hE s N) 1 1 F hu (some l) f).val g -
        ((laurentOrbitOperator hE s hs F l) f).val g =
      read l (unitSymbol hE s N g) • f.val g -
        l ((s.rep g).conj (grading hE)) • f.val g
  rw [hLg, hA] <;> rfl

end BMSZ.Theory.LeviExtension.Effective
