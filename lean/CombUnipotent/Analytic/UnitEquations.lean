import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.UnitCurveIntegration
import CombUnipotent.Analytic.UnitPathConnected
import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.Criterion
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios
import CombUnipotent.Analytic.DifferentialComparison

/-! # Defect and integrality conditions inside the algebra -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_integral_equation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (p a : R) :
    AnalyticallyIntegral (unitData R) p a ↔ SemisimpleElement a ∧ NormedSpace.exp ((2 * π * Complex.I : ℂ) • a) = NormedSpace.exp ((π * Complex.I : ℂ) • p) := by
  unfold AnalyticallyIntegral neutralExp
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, congrArg (fun v : Rˣ => (v : R)) h⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, Units.ext h⟩

theorem unit_even_equation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (p h : R) :
    AnalyticallyEven (unitData R) p h ↔ SemisimpleElement h ∧ NormedSpace.exp ((π * Complex.I : ℂ) • h) = NormedSpace.exp ((π * Complex.I : ℂ) • p) := by
  rw [analytic_at_half, semisimple_smul_iff (show (2 : ℂ)⁻¹ ≠ 0 by norm_num)]
  apply and_congr_right'
  unfold neutralExp
  constructor
  · intro he
    exact congrArg (fun v : Rˣ => (v : R)) he
  · intro he
    apply Units.ext
    exact he

theorem unit_defect_value {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (p h : R) :
    (↑(neutralDefect (unitData R) p h) : R) = NormedSpace.exp ((π * Complex.I : ℂ) • h) * NormedSpace.exp ((-π * Complex.I : ℂ) • p) := by
  rw [neg_mul, neg_smul]
  rfl

theorem unit_even_commuting {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {p h : R} (hs : SemisimpleElement h) (hc : Commute h p) :
    AnalyticallyEven (unitData R) p h ↔ unitExp ((π * Complex.I : ℂ) • (h - p)) = 1 := by
  have hcomm : Commute ((π * Complex.I : ℂ) • h) ((π * Complex.I : ℂ) • p) := by
    change ((π * Complex.I : ℂ) • h) * ((π * Complex.I : ℂ) • p) =
      ((π * Complex.I : ℂ) • p) * ((π * Complex.I : ℂ) • h)
    simp only [smul_mul_assoc, mul_smul_comm, hc.eq]
  rw [analytic_equation (unitData R) p hs]
  change unitExp ((π * Complex.I : ℂ) • h) =
      unitExp ((π * Complex.I : ℂ) • p) ↔
    unitExp ((π * Complex.I : ℂ) • (h - p)) = 1
  rw [smul_sub]
  exact (unit_exp_sub_criterion hcomm).symm

theorem unit_generated_neutral_commutes {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [FiniteDimensional ℂ R] {p : R} (hp : PrincipalGenerators p) (x : R) :
    Commute (NormedSpace.exp ((π * Complex.I : ℂ) • p)) x := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  have hmem : neutralExp (unitData R) p ∈ Subgroup.center Rˣ :=
    principal_central (unitData R) hp
  have hx := (unit_adjoint_center_test (neutralExp (unitData R) p)).mp hmem x
  exact hx

end BMSZ.Counting.Analytic
