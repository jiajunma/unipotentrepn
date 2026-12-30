import CombUnipotent.LeviExtension.SectionExtendedScalar
import CombUnipotent.LeviExtension.LaurentUnitScalarValue
import CombUnipotent.LeviExtension.LaurentOrbitOperator
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # The unit orbit operator becomes scalar after evaluation and base change -/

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

/-- The unit orbit operator becomes scalar after evaluation and base change. -/
theorem laurent_unit_grading (hl : H ≤ levi s E) (D : H → End ℂ N) (hs : ClassicalCover s) (l : Coordinate V) :
    ∀ x : Ω ⊗[ℂ] ↥(covariantModule hE hl D),
      ((covariantEvaluation hE hl D).baseChange Ω)
        (((laurentOrbitOperator hE s hs (covariantModule hE hl D) l).baseChange Ω) x) =
        l (grading hE) • ((covariantEvaluation hE hl D).baseChange Ω) x := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v ihu ihv =>
      simp only [map_add, ihu, ihv, smul_add]
  | tmul a f =>
      simp only [LinearMap.baseChange_tmul,
        laurent_unit_scalar_value hE s hl D hs l,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul]

end BMSZ.Theory.LeviExtension.Effective
