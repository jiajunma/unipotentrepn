import CombUnipotent.LeviExtension.SectionUnitOperator
import CombUnipotent.LeviExtension.LaurentUnitScalarValue
import CombUnipotent.LeviExtension.LaurentMiddleOperator
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Evaluate the middle operator by subtracting the two scalar contributions -/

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

/-- Evaluate the middle operator by subtracting the two scalar contributions. -/
theorem laurent_unit_middle_value (hx : Mixed.OnSlice hE.adapted.space N) (hl : H ≤ levi s E) (D : H → End ℂ N) (hs : ClassicalCover s) (hu : ∀ b : unitRing hE s N, ∀ x ∈ covariantModule hE hl D, b.val • x ∈ covariantModule hE hl D) (l : Coordinate V) :
    ∀ f : ↥(covariantModule hE hl D), covariantEvaluation hE hl D ((laurentMiddleOperator hE s hs (covariantModule hE hl D) hu l) f) = middleEntryOperator N (l.comp (middleLift hE)) (covariantEvaluation hE hl D f) := by
  classical
  intro f
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  letI : Module (unitRing hE s N) ↥(covariantModule hE hl D) :=
    stableFunctionModule _ (covariantModule hE hl D) hu
  have hC :
      covariantEvaluation hE hl D
          ((sectionCoefficientAction (unitSymbol hE s N) 1 1
            (covariantModule hE hl D) hu (some l)) f) =
        l (grading hE) • covariantEvaluation hE hl D f +
          middleEntryOperator N (l.comp (middleLift hE))
            (covariantEvaluation hE hl D f) := by
    exact section_unit_operator hE s hx hl D hu l f
  have hA :=
    laurent_unit_scalar_value (hE := hE) (s := s) hl D hs l f
  change covariantEvaluation hE hl D
      (sectionCoefficientAction (unitSymbol hE s N) 1 1
        (covariantModule hE hl D) hu (some l) f) -
      covariantEvaluation hE hl D
        (laurentOrbitOperator hE s hs (covariantModule hE hl D) l f) = _
  rw [hC, hA]
  abel

end BMSZ.Theory.LeviExtension.Effective
