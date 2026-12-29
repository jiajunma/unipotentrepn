import CombUnipotent.Analytic.UnitLieMap
import CombUnipotent.Analytic.UnitEquations
import CombUnipotent.Analytic.ReferenceTransport
import CombUnipotent.Analytic.OrbitCriteria
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.AutomorphismCriteria
import CombUnipotent.Analytic.IntegralImages

/-! # Central squares and the exponential test on an orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_orbit_equation {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {p : R} (hp : PrincipalGenerators p) {O : Set R} {x e f : R}
    (r : Represents (unitData R) O x e f) :
    AnalyticOrbit (unitData R) p O ↔ NormedSpace.exp ((π * Complex.I : ℂ) • x) = NormedSpace.exp ((π * Complex.I : ℂ) • p) := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  rw [analytic_orbit_spec (unitData R) hp r, unit_even_equation]
  exact and_iff_right (show SemisimpleElement x from neutral_span r.1)

theorem unit_neutral_square_center {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {x e f : R} (t : Triple x e f) :
    unitExp ((π * Complex.I : ℂ) • x) ^ 2 ∈ Subgroup.center Rˣ := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  simpa [neutralExp, unitData] using (neutral_square_central (unitData R) t)

end BMSZ.Counting.Analytic
