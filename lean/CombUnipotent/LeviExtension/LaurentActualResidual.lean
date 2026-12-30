import CombUnipotent.LeviExtension.LaurentEvaluatedResidual
import CombUnipotent.LeviExtension.WittScalarPoint
import CombUnipotent.LeviExtension.LaurentEvaluationEntry
import CombUnipotent.LeviExtension.LaurentUnitGrading
import CombUnipotent.LeviExtension.LaurentUnitRemainder
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.MiddleEntryValue
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Apply the evaluated residual identity to the unit entry -/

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

/-- Apply the evaluated residual identity to the unit entry. -/
theorem laurent_actual_residual
    (hl : H ≤ levi s E)
    (D : H → End ℂ N)
    (M : Submodule (orbitAlgebra s (grading hE))
      (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥(covariantModule hE hl D)))
    (hJ : ∀ (i : ℤ) (f : ↥(covariantModule hE hl D)) (g : G),
      (J.symm (Finsupp.single i f)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm
          (Finsupp.single i (f.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ (covariantModule hE hl D),
      b.val • x ∈ (covariantModule hE hl D))
    (l : Coordinate V)
    (c : Ω)
    (hc₀ : c ≠ 0)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) :
    ∀ x : Ω ⊗[ℂ] ↥M,
      (((covariantEvaluation hE hl D).baseChange Ω).comp
          (laurentSectionEvaluation (M := ↥M)
            (F := ↥(covariantModule hE hl D)) Ω J c))
        ((sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm
            (some l)).baseChange Ω x -
          (read l (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) +
            (middleLift hE).lTensor Ω y)) • x) =
      middleEntryValue N y (l.comp (middleLift hE))
        ((((covariantEvaluation hE hl D).baseChange Ω).comp
          (laurentSectionEvaluation (M := ↥M)
            (F := ↥(covariantModule hE hl D)) Ω J c)) x) := by
  intro x
  have hmain := laurent_evaluated_residual
    (v := laurentSectionEvaluation (M := ↥M)
      (F := ↥(covariantModule hE hl D)) Ω J c)
    (e := (covariantEvaluation hE hl D).baseChange Ω)
    (T := (sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm
      (some l)).baseChange Ω)
    (A := (laurentOrbitOperator hE s hs (covariantModule hE hl D) l).baseChange Ω)
    (B := (laurentMiddleOperator hE s hs (covariantModule hE hl D) hu l).baseChange Ω)
    (a := l (grading hE))
    (c := c)
    (w := read (l.comp (middleLift hE)) y)
    (L := (middleEntryOperator N (l.comp (middleLift hE))).baseChange Ω)
    (hT := by
      simpa using laurent_evaluation_entry
        (hE := hE) (s := s) (Ω := Ω)
        (F := covariantModule hE hl D) (M := M) (J := J) (hJ := hJ)
        (hm := hm) (hx := hx) (hs := hs) (hu := hu) (l := l) (c := c) (hc := hc₀))
    (hA := laurent_unit_grading (hE := hE) (s := s) (Ω := Ω)
      (hl := hl) (D := D) (hs := hs) (l := l))
    (hB := laurent_unit_remainder (hE := hE) (s := s) (Ω := Ω)
      (hl := hl) (D := D) (hx := hx) (hs := hs) (hu := hu) (l := l))
  rw [witt_scalar_point (hE := hE) (Ω := Ω) c y l]
  simpa only [middleEntryValue] using hmain x

end BMSZ.Theory.LeviExtension.Effective
