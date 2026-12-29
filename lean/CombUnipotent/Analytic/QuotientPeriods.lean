import CombUnipotent.Analytic.QuotientChart
import CombUnipotent.Analytic.DefectLattice
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.GradedImages

/-! # Integrality and the image of the neutral obstruction in a central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_integral_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p x : L) :
    AnalyticallyIntegral (quotientData D N hN hd) p x ↔ SemisimpleElement x ∧ periodDefect D p x ∈ N := by
  simpa only [LinearMap.id_apply, QuotientGroup.ker_mk'] using
    (period_pullback D (quotientData D N hN hd) (QuotientGroup.mk' N)
      (LinearMap.id : L →ₗ[ℂ] L) (fun _ => rfl) p x)

theorem quotient_defect_central {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) [PreconnectedSpace G] {p h : L}
    (hp : PrincipalGenerators p) (hs : SemisimpleElement h) :
    neutralDefect (quotientData D N hN hd) p h ∈ Subgroup.center (G ⧸ N) ↔ neutralDefect D p h ∈ Subgroup.center G := by
  letI : PreconnectedSpace (G ⧸ N) :=
    (QuotientGroup.mk'_surjective N).denseRange.preconnectedSpace
      (QuotientGroup.continuous_mk (N := N))
  exact (defect_central_iff (quotientData D N hN hd) hp hs).trans
    (defect_central_iff D hp hs).symm

end BMSZ.Counting.Analytic
