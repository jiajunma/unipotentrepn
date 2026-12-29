import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Representatives and analytic evenness on a discrete central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_even_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (O : Set L) :
    EvenOrbit (quotientData D N hN hd) O ↔ EvenOrbit D O := by
  have horb : ∀ e : L, adjointOrbit (quotientData D N hN hd) e = adjointOrbit D e :=
    fun e => quotient_orbit_range D N hN e
  simp only [EvenOrbit, Represents, horb]

theorem quotient_orbit_lifts {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p : L} {O : Set L}
    (ha : AnalyticOrbit D p O) :
    AnalyticOrbit (quotientData D N hN hd) p O := by
  obtain ⟨h, e, f, ⟨t, hO⟩, he⟩ := ha
  refine ⟨h, e, f, ⟨t, ?_⟩, ?_⟩
  · exact hO.trans (quotient_orbit_range D N hN e).symm
  · obtain ⟨hs, hn⟩ := (analytic_at_half D p h).mp he
    exact (analytic_at_half (quotientData D N hN hd) p h).mpr
      ⟨hs, congrArg (QuotientGroup.mk' N) hn⟩

theorem least_quotient_solution {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p : L) {h : L}
    (ha : AnalyticallyEven (quotientData D N hN hd) p h) :
    defectGroup D p h ≤ N ∧ IsDiscrete (defectGroup D p h : Set G) := by
  have he := ((analytic_at_half (quotientData D N hN hd) p h).mp ha).2
  change (↑(neutralExp D h) : G ⧸ N) = ↑(neutralExp D p) at he
  have hk : killsDefect D N p h := by
    unfold killsDefect neutralDefect
    rw [← div_eq_mul_inv]
    exact (QuotientGroup.eq_iff_div_mem (N := N)).mp he
  exact ⟨(defect_le_iff D N p h).mpr hk, discrete_defect_group D N hd hk⟩

end BMSZ.Counting.Analytic
