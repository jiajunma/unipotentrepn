import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Representatives and analytic evenness on a discrete central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_represents {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (O : Set L) (h e f : L) :
    Represents (quotientData D N hN hd) O h e f ↔ Represents D O h e f := by
  have h_orbit : adjointOrbit (quotientData D N hN hd) e = adjointOrbit D e := by
    exact quotient_orbit_range D N hN e
  unfold Represents
  rw [h_orbit]

theorem quotient_even_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (O : Set L) :
    EvenOrbit (quotientData D N hN hd) O ↔ EvenOrbit D O := by
  have horb : ∀ e : L, adjointOrbit (quotientData D N hN hd) e = adjointOrbit D e :=
    fun e => quotient_orbit_range D N hN e
  simp only [EvenOrbit, Represents, horb]

theorem quotient_orbit_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) [PreconnectedSpace G] [T2Space G]
    {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L} (r : Represents D O h e f) :
    AnalyticOrbit (quotientData D N hN hd) p O ↔ defectGroup D p h ≤ N := by
  letI : IsClosed (N : Set G) := N.isClosed_of_isDiscrete hd
  letI : PreconnectedSpace (G ⧸ N) :=
    (QuotientGroup.mk'_surjective N).denseRange.preconnectedSpace
      (QuotientGroup.continuous_mk (N := N))
  have r' : Represents (quotientData D N hN hd) O h e f :=
    ⟨r.1, r.2.trans (quotient_orbit_range D N hN e).symm⟩
  rw [analytic_orbit_spec (quotientData D N hN hd) hp r',
    analytic_equation (quotientData D N hN hd) p
      (show SemisimpleElement h from neutral_span r.1),
    defect_le_iff D N p h]
  unfold killsDefect neutralDefect
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem (N := N)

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

theorem quotient_orbit_even_source {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p : L}
    (hp : PrincipalGenerators p) {O : Set L} (ha : AnalyticOrbit (quotientData D N hN hd) p O) :
    EvenOrbit D O := by
  obtain ⟨h, e, f, r, hw⟩ := orbit_even (quotientData D N hN hd) hp O ha
  exact ⟨h, e, f, ⟨r.1, r.2.trans (quotient_orbit_range D N hN e)⟩, hw⟩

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

theorem quotient_detect_nontrivial {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p h e f : L}
    (u : Triple h e f) (ha : AnalyticallyEven (quotientData D N hN hd) p h)
    (hn : ¬ AnalyticallyEven D p h) :
    ∃ z ∈ N, z ≠ 1 ∧ z = neutralDefect D p h := by
  have hmap : ∀ x : L, neutralExp (quotientData D N hN hd) x = QuotientGroup.mk' N (neutralExp D x) := by
    intro x
    simp [neutralExp, quotientData, map_mul, map_inv] <;> rfl
  have h1 : neutralExp (quotientData D N hN hd) h = neutralExp (quotientData D N hN hd) p :=
    ((analytic_at_half (quotientData D N hN hd) p h).mp ha).2
  have hmk : QuotientGroup.mk' N (neutralExp D h) = QuotientGroup.mk' N (neutralExp D p) :=
    (hmap h).symm.trans (h1.trans (hmap p))
  have hmem : neutralExp D h / neutralExp D p ∈ N :=
    (QuotientGroup.eq_iff_div_mem (N := N)).mp hmk
  rw [div_eq_mul_inv] at hmem
  refine ⟨neutralDefect D p h, hmem, ?_, rfl⟩
  intro hz
  have hz' : neutralExp D h * (neutralExp D p)⁻¹ = 1 := hz
  exact hn ((analytic_equation D p (show SemisimpleElement h from neutral_span u)).mpr (mul_inv_eq_one.mp hz'))

end BMSZ.Counting.Analytic
