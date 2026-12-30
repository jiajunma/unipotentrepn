import CombUnipotent.LeviExtension.LaurentOrbitOperatorValue
import CombUnipotent.LeviExtension.LaurentOrbitOperator
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Evaluate the orbit operator at the identity -/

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

open LaurentPolynomial

/-- Evaluate the orbit operator at the identity. -/
theorem laurent_unit_scalar_value (hl : H ≤ levi s E) (D : H → End ℂ N) (hs : ClassicalCover s) (l : Coordinate V) :
    ∀ f : ↥(covariantModule hE hl D),
      covariantEvaluation hE hl D
          (laurentOrbitOperator hE s hs (covariantModule hE hl D) l f) =
        l (grading hE) • covariantEvaluation hE hl D f := by
  intro f
  change (laurentOrbitOperator hE s hs (covariantModule hE hl D) l f).val 1 =
    l (grading hE) • f.val 1
  rw [laurent_orbit_operator_value (hE := hE) (s := s)
    (F := covariantModule hE hl D) (hs := hs) (l := l) (f := f) (g := 1)]
  simp
  rfl

end BMSZ.Theory.LeviExtension.Effective
