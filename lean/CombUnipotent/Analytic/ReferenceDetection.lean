import CombUnipotent.Analytic.OrbitComparison
import CombUnipotent.Analytic.AutomorphismCriteria
import CombUnipotent.Analytic.OrbitPreimage
import CombUnipotent.Analytic.QuotientPeriods

/-! # Recovery of the reference exponential from analytic tests -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem reference_detect_integrality {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {p q : L} (hp : SemisimpleElement p) :
    (∀ x, AnalyticallyIntegral D p x → AnalyticallyIntegral D q x) ↔ neutralExp D p = neutralExp D q := by
  constructor
  · intro H
    have he : AnalyticallyEven D p p := (analytic_equation D p hp).mpr rfl
    have he' : AnalyticallyIntegral D q ((2 : ℂ)⁻¹ • p) :=
      H ((2 : ℂ)⁻¹ • p) he
    exact (analytic_equation D q hp).mp he'
  · intro hEq x hx
    unfold AnalyticallyIntegral at hx ⊢
    exact ⟨hx.1, hx.2.trans hEq⟩

theorem reference_detect_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p u v q : L} (hq : PrincipalGenerators q) (t : Triple p u v) :
    AnalyticOrbit D q (adjointOrbit D u) ↔ neutralExp D p = neutralExp D q := by
  exact (analytic_orbit_spec D hq (O := adjointOrbit D u) (h := p) (e := u) (f := v) ⟨t, rfl⟩).trans (analytic_equation D q (h := p) (neutral_span t))

end BMSZ.Counting.Analytic
