import CombUnipotent.LeviExtension.SectionUnitOperator
import CombUnipotent.LeviExtension.MiddleEntryValue
import CombUnipotent.LeviExtension.StableResidualRegular
import CombUnipotent.LeviExtension.WittScalarPoint
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.StableFunctionTower

/-! # The residual identity follows by base change -/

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The residual identity follows by base change. -/
theorem section_unit_residual
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hl : H ≤ levi s E)
    (D : H → End ℂ N)
    (h : ∀ b : unitRing hE s N, ∀ x ∈ covariantModule hE hl D, b.val • x ∈ covariantModule hE hl D)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (l : Coordinate V) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    letI : Module (unitRing hE s N) ↥(covariantModule hE hl D) := stableFunctionModule _ (covariantModule hE hl D) h
    letI : IsScalarTower ℂ (unitRing hE s N) ↥(covariantModule hE hl D) := stable_function_tower _ (covariantModule hE hl D) h
    letI : Module (unitRing hE s N) (Ω ⊗[ℂ] ↥(covariantModule hE hl D)) := actionExtensionModule Ω (unitRing hE s N) ↥(covariantModule hE hl D)
    ∀ x : Ω ⊗[ℂ] ↥(covariantModule hE hl D),
      (covariantEvaluation hE hl D).baseChange Ω
          (totalCoefficient (unitSymbol hE s N) 1 1 (some l) • x -
            totalValue (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1 (some l) • x) =
        middleEntryValue N y (l.comp (middleLift hE)) ((covariantEvaluation hE hl D).baseChange Ω x) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  letI : Module (unitRing hE s N) ↥(covariantModule hE hl D) :=
    stableFunctionModule _ (covariantModule hE hl D) h
  letI : IsScalarTower ℂ (unitRing hE s N) ↥(covariantModule hE hl D) :=
    stable_function_tower _ (covariantModule hE hl D) h
  letI : Module (unitRing hE s N) (Ω ⊗[ℂ] ↥(covariantModule hE hl D)) :=
    actionExtensionModule Ω (unitRing hE s N) ↥(covariantModule hE hl D)
  let b : unitRing hE s N := totalCoefficient (unitSymbol hE s N) 1 1 (some l)
  let a : ℂ := l (grading hE)
  let L : End ℂ N := middleEntryOperator N (l.comp (middleLift hE))
  let w : Ω := read (l.comp (middleLift hE)) y
  have h' : ∀ m : ↥(covariantModule hE hl D),
      covariantEvaluation hE hl D (b • m) =
        a • covariantEvaluation hE hl D m + L (covariantEvaluation hE hl D m) := by
    intro m
    simpa only [b, a, L] using
      (section_unit_operator (hE := hE) (s := s) hx hl D h l m)
  have hr := stable_residual_regular (Ω := Ω)
    (B := unitRing hE s N) (M := ↥(covariantModule hE hl D))
    (covariantEvaluation hE hl D) b a L h' w
  have hscalar :
      totalValue (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) 1 (some l) =
        algebraMap ℂ Ω a + w := by
    change read l (((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) =
      algebraMap ℂ Ω a + w
    have hw := witt_scalar_point (hE := hE) (1 : Ω) y l
    simp only [one_smul, one_mul] at hw
    simpa only [a, w] using hw
  intro x
  rw [hscalar]
  change (covariantEvaluation hE hl D).baseChange Ω
      (b • x - (algebraMap ℂ Ω a + w) • x) =
    L.baseChange Ω ((covariantEvaluation hE hl D).baseChange Ω x) -
      w • (covariantEvaluation hE hl D).baseChange Ω x
  exact hr x

end BMSZ.Theory.LeviExtension.Effective
