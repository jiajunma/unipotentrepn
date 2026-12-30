import CombUnipotent.LeviExtension.StablePointMiddle
import CombUnipotent.LeviExtension.StableFunctionCoefficient
import CombUnipotent.LeviExtension.CovariantEvaluation
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Coefficient action evaluates to the unit action -/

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
/-- Coefficient action evaluates to the unit action. -/
theorem section_unit_operator (hx : Mixed.OnSlice hE.adapted.space N) (hl : H ≤ levi s E) (D : H → End ℂ N) (h : ∀ b : unitRing hE s N, ∀ x ∈ covariantModule hE hl D, b.val • x ∈ covariantModule hE hl D) (l : Coordinate V) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    letI : Module (unitRing hE s N) ↥(covariantModule hE hl D) := stableFunctionModule _ (covariantModule hE hl D) h
    ∀ x : ↥(covariantModule hE hl D),
      covariantEvaluation hE hl D (totalCoefficient (unitSymbol hE s N) 1 1 (some l) • x) =
        l (grading hE) • covariantEvaluation hE hl D x +
          middleEntryOperator N (l.comp (middleLift hE)) (covariantEvaluation hE hl D x) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  letI : Module (unitRing hE s N) ↥(covariantModule hE hl D) :=
    stableFunctionModule _ (covariantModule hE hl D) h
  intro x
  let b : unitRing hE s N :=
    totalCoefficient (unitSymbol hE s N) 1 1 (some l)
  have hbval : (b • x).val = b.val • x.val :=
    stable_function_coefficient (unitRing hE s N)
      (covariantModule hE hl D) h b x
  have heval :
      covariantEvaluation hE hl D (b • x) =
        read l (unitSymbol hE s N 1) • x.val 1 := by
    change (b • x).val 1 = _
    calc
      (b • x).val 1 = (b.val • x.val) 1 := congrArg (fun f => f 1) hbval
      _ = _ := by rfl
  change covariantEvaluation hE hl D (b • x) = _
  calc
    covariantEvaluation hE hl D (b • x) =
        read l (unitSymbol hE s N 1) • x.val 1 := heval
    _ = l (grading hE) • x.val 1 +
          middleEntryOperator N (l.comp (middleLift hE)) (x.val 1) :=
      stable_point_middle hE s hx l (x.val 1)
    _ = l (grading hE) • covariantEvaluation hE hl D x +
          middleEntryOperator N (l.comp (middleLift hE))
            (covariantEvaluation hE hl D x) := by rfl

end BMSZ.Theory.LeviExtension.Effective
