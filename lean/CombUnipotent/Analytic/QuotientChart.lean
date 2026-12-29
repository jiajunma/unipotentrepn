import CombUnipotent.Analytic.CentralProjection
import CombUnipotent.Analytic.CentralPeriods
import CombUnipotent.Analytic.ObstructionGroup

/-! # Exponential data on a discrete central quotient -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_chart {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hd : IsDiscrete (N : Set G)) :
    ∃ U ∈ 𝓝 (0 : L), Set.InjOn (quotientExp D N) U := by
  obtain ⟨U, hU, hi⟩ := D.chart
  obtain ⟨V, ho, hv, hj⟩ :=
    (N.isQuotientCoveringMap hd).isLocalHomeomorph.isLocallyInjective (1 : G)
  refine ⟨U ∩ D.exp ⁻¹' V, inter_mem hU ?_, ?_⟩
  · apply D.continuous_exp.continuousAt.preimage_mem_nhds
    rw [D.exp_zero]
    exact ho.mem_nhds hv
  · intro x hx y hy hxy
    exact hi hx.1 hy.1 (hj hx.2 hy.2 hxy)

theorem quotient_conjugate {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (g : G ⧸ N) (x : L) :
    quotientExp D N (quotientAdj D N hN g x) = g * quotientExp D N x * g⁻¹ := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N g
  change QuotientGroup.mk' N (D.exp (D.adj k x)) =
    QuotientGroup.mk' N k * QuotientGroup.mk' N (D.exp x) * (QuotientGroup.mk' N k)⁻¹
  rw [D.conjugate k x, map_mul, map_mul, map_inv]

theorem discrete_defect_group {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (N : Subgroup G) (hd : IsDiscrete (N : Set G))
    {p h : L} (hk : killsDefect D N p h) :
    IsDiscrete (defectGroup D p h : Set G) := by
  apply hd.mono
  change defectGroup D p h ≤ N
  exact (Subgroup.closure_le N).2 (Set.singleton_subset_iff.mpr hk)

/-- The same Lie algebra is valid after dividing by a discrete subgroup of the
center. All chart properties are obtained from the covering projection. -/
def quotientData {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hd : IsDiscrete (N : Set G)) :
    ExpData (G ⧸ N) L where
  adj := quotientAdj D N hN
  bracket := quotient_bracket D N hN
  exp := quotientExp D N
  continuous_exp := quotient_continuous D N
  exp_zero := (congrArg (QuotientGroup.mk' N) D.exp_zero).trans (map_one _)
  chart := quotient_chart D N hd
  full := quotient_full D N
  conjugate := quotient_conjugate D N hN
  adj_exp := quotient_exp_action D N hN

end BMSZ.Counting.Analytic
