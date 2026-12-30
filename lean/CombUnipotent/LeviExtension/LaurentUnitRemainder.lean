import CombUnipotent.LeviExtension.SectionExtendedIntertwine
import CombUnipotent.LeviExtension.LaurentUnitMiddleValue
import CombUnipotent.LeviExtension.LaurentMiddleOperator
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # Base-changed middle remainders intertwine unit covariant evaluation -/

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

/-- Base-changed middle remainders intertwine unit covariant evaluation. -/
theorem laurent_unit_remainder (hl : H ≤ levi s E) (D : H → End ℂ N) (hx : Mixed.OnSlice hE.adapted.space N) (hs : ClassicalCover s) (hu : ∀ b : unitRing hE s N, ∀ z ∈ covariantModule hE hl D, b.val • z ∈ covariantModule hE hl D) (l : Coordinate V) : ∀ x : Ω ⊗[ℂ] ↥(covariantModule hE hl D), (covariantEvaluation hE hl D).baseChange Ω ((laurentMiddleOperator hE s hs (covariantModule hE hl D) hu l).baseChange Ω x) = (middleEntryOperator N (l.comp (middleLift hE))).baseChange Ω ((covariantEvaluation hE hl D).baseChange Ω x) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | tmul a b =>
      simp only [LinearMap.baseChange_tmul,
        laurent_unit_middle_value hE s hx hl D hs hu l]

end BMSZ.Theory.LeviExtension.Effective
