import CombUnipotent.Analytic.OrbitComparison
import CombUnipotent.Analytic.AutomorphismCriteria
import CombUnipotent.Analytic.OrbitPreimage
import CombUnipotent.Analytic.QuotientPeriods

/-! # Equality of the reference tests in a central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_reference_agreement {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hn : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p q : L}
    (hp : SemisimpleElement p) :
    (∀ x, AnalyticallyIntegral (quotientData D N hn hd) p x ↔ AnalyticallyIntegral (quotientData D N hn hd) q x) ↔ neutralDefect D q p ∈ N := by
  constructor
  · intro h
    have hleft : AnalyticallyIntegral (quotientData D N hn hd) p ((2 : ℂ)⁻¹ • p) :=
      (analytic_equation (quotientData D N hn hd) p hp).2 rfl
    have hqint : AnalyticallyIntegral (quotientData D N hn hd) q ((2 : ℂ)⁻¹ • p) :=
      (h _).mp hleft
    have hqx :=
      (quotient_integral_iff D N hn hd q ((2 : ℂ)⁻¹ • p)).mp hqint
    have hdef := hqx.2
    rw [neutral_of_period D q p] at hdef
    exact hdef
  · intro hq x
    rw [quotient_integral_iff D N hn hd p x,
      quotient_integral_iff D N hn hd q x]
    have hc : periodDefect D q x ∈ N ↔ periodDefect D p x ∈ N :=
      period_quotient_change D N (p := q) (p' := p) hq x
    constructor
    · intro hx
      exact ⟨hx.1, hc.mpr hx.2⟩
    · intro hx
      exact ⟨hx.1, hc.mp hx.2⟩

end BMSZ.Counting.Analytic
