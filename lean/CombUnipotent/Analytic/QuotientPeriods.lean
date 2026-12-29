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

theorem quotient_period_subgroup {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p x : L) :
    periodDefect (quotientData D N hN hd) p x = 1 ↔ periodDefect D p x ∈ N := by
  have h := period_image D (quotientData D N hN hd) (QuotientGroup.mk' N) LinearMap.id (fun _ => rfl) p x
  change QuotientGroup.mk' N (periodDefect D p x) = periodDefect (quotientData D N hN hd) p x at h
  rw [← h]
  exact QuotientGroup.eq_one_iff (N := N) (periodDefect D p x)

theorem quotient_defect_map {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) (p h : L) :
    defectGroup (quotientData D N hN hd) p h = (defectGroup D p h).map (QuotientGroup.mk' N) := by
  exact (defect_group_map D (quotientData D N hN hd) (QuotientGroup.mk' N) LinearMap.id (fun _ => rfl) p h).symm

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

theorem quotient_principal_choice {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) [PreconnectedSpace G]
    [T2Space G] {p u v p' u' v' : L} (hp : PrincipalGenerators p) (t : Triple p u v)
    (s : Triple p' u' v') (hu : u' ∈ adjointOrbit D u) :
    neutralExp (quotientData D N hN hd) p' = QuotientGroup.mk' N (neutralExp D p) := by
  have h : neutralExp D p' = neutralExp D p := principal_independent D hp t s hu
  have hmap : QuotientGroup.mk' N (neutralExp D p') =
      QuotientGroup.mk' N (neutralExp D p) :=
    congrArg (QuotientGroup.mk' N) h
  have hnat : neutralExp (quotientData D N hN hd) p' =
      QuotientGroup.mk' N (neutralExp D p') := by
    simp [neutralExp, neutralDefect, periodDefect, quotientData, quotientAdj, quotientExp,
      map_mul, map_inv]
  exact hnat.trans hmap

theorem quotient_noncentral_obstruction {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p h : L}
    (hp : PrincipalGenerators p) (hn : ¬ EvenWeights h) :
    ¬ AnalyticallyEven (quotientData D N hN hd) p h := by
  intro he
  exact hn (analytic_even (quotientData D N hN hd) hp he)

theorem quotient_spectrum_obstruction {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G)
    [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) {p x : L}
    (hp : PrincipalGenerators p) (hx : AnalyticallyIntegral (quotientData D N hN hd) p x) {v : L}
    (hv : v ≠ 0) {a : ℂ} (ha : ⁅x, v⁆ = a • v) :
    ∃ n : ℤ, a = (n : ℂ) := by
  refine period_integral_quotient D N hN hp ?_ hv ha
  rw [periodDefect, ← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem (N := N)]
  simpa [neutralExp, quotientData, quotientExp, map_mul, map_inv] using hx.2

end BMSZ.Counting.Analytic
