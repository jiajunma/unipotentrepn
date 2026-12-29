import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.UnitNeutralTests
import CombUnipotent.Analytic.QuotientOrbits

/-! # Principal choices and orbit equations in a finite-dimensional unit group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_principal_value {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (hu : UniquePrincipal (unitData R)) {p u v : R} (w : PrincipalWitness
    p u v) {h e f : R} (t : Triple h e f) (hm : MinimalCentralizer e) :
    neutralExp (unitData R) h = neutralExp (unitData R) p := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact principal_independent (unitData R) w.2.1 w.1 t (hu p u v h e f w.1 t w.2.2 hm)

theorem unit_principal_integrality {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace
    R] [FiniteDimensional ℂ R] (hu : UniquePrincipal (unitData R)) {p u v : R} (w :
    PrincipalWitness p u v) {h e f : R} (t : Triple h e f) (hm : MinimalCentralizer e) (a : R) :
    AnalyticallyIntegral (unitData R) h a ↔ AnalyticallyIntegral (unitData R) p a := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact principal_integrality_unique (unitData R) hu w t hm a

theorem unit_orbit_even_spec {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {O : Set R} {h e f : R} (r : Represents (unitData R) O h e f) :
    EvenOrbit (unitData R) O ↔ EvenWeights h := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact even_orbit_spec (unitData R) r

theorem unit_orbit_neutral_spec {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {p : R} (hp : PrincipalGenerators p) {O : Set R} {h e f : R} (r :
    Represents (unitData R) O h e f) :
    AnalyticOrbit (unitData R) p O ↔ neutralExp (unitData R) h = neutralExp (unitData R) p := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact (analytic_orbit_spec (unitData R) hp r).trans
    (analytic_equation (unitData R) p
      (show SemisimpleElement h from neutral_span r.1))

theorem unit_central_neutral {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {h e f : R} (t : Triple h e f) :
    neutralExp (unitData R) h ∈ Subgroup.center Rˣ ↔ EvenWeights h := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact central_iff_even (unitData R) (show SemisimpleElement h from neutral_span t)

theorem unit_quotient_neutral {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (N : Subgroup Rˣ) [N.Normal] (hN : N ≤ Subgroup.center Rˣ) (hd :
    IsDiscrete (N : Set Rˣ)) {p : R} (hp : PrincipalGenerators p) {O : Set R} {h e f : R} (r :
    Represents (unitData R) O h e f) :
    AnalyticOrbit (quotientData (unitData R) N hN hd) p O ↔ neutralDefect (unitData R) p h ∈ N
      := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  exact (quotient_orbit_iff (unitData R) N hN hd hp r).trans
    (defect_le_iff (unitData R) N p h)

end BMSZ.Counting.Analytic
