import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Central images, the zero orbit and analytic evenness in a tower -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_center_image {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] (N : Subgroup G) [N.Normal] (hd : IsDiscrete (N : Set G)) :
    Subgroup.center (G ⧸ N) = (Subgroup.center G).map (QuotientGroup.mk' N) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨g, neutral_lift_central N g hq hd, rfl⟩
  · intro q hq
    obtain ⟨g, hg, rfl⟩ := hq
    change g ∈ Subgroup.center G at hg
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    simpa only [map_mul] using
      congrArg (QuotientGroup.mk' N) (Subgroup.mem_center_iff.mp hg x)

theorem central_kernel_period_neutral {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p : L) :
    AnalyticallyEven (quotientData D N hN hd) p 0 ↔ neutralExp D p ∈ N := by
  rw [zero_analytic]
  first
  | exact QuotientGroup.eq_one_iff (N := N) (neutralExp D p)
  | simpa [neutralExp, quotientData, map_mul, map_inv] using QuotientGroup.eq_one_iff (N := N) (neutralExp D p)

theorem quotient_even_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p : L) {h e f : L} (t : Triple h e f) :
    AnalyticallyEven (quotientData D N hN hd) p h ↔ killsDefect D N p h := by
  rw [analytic_equation (quotientData D N hN hd) p
    (show SemisimpleElement h from neutral_span t)]
  change ((↑(neutralExp D h) : G ⧸ N) = ↑(neutralExp D p)) ↔
    neutralExp D h * (neutralExp D p)⁻¹ ∈ N
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem (N := N)

theorem tower_analytic_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (P : Subgroup G) [P.Normal]
    (hP : P ≤ Subgroup.center G) (hz : IsDiscrete (P : Set G)) (hNP : N ≤ P) {p : L} {O : Set L}
    (ho : AnalyticOrbit (quotientData D N hN hd) p O) :
    AnalyticOrbit (quotientData D P hP hz) p O := by
  obtain ⟨h, e, f, r, hEven⟩ := ho
  refine ⟨h, e, f, ⟨r.1, ?_⟩, hEven.1, ?_⟩
  · exact r.2.trans ((quotient_orbit_range D N hN e).trans
      (quotient_orbit_range D P hP e).symm)
  · exact congrArg (fun g => QuotientGroup.map N P (MonoidHom.id G) hNP g) hEven.2

end BMSZ.Counting.Analytic
