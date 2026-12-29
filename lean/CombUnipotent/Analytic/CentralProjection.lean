import CombUnipotent.Analytic.CentralQuotient
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # The adjoint action of the quotient and the center of a covering group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem quotient_full {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] :
    Set.range (quotientExp D N) ∈ 𝓝 (1 : G ⧸ N) := by
  have h : (QuotientGroup.mk' N) '' Set.range D.exp ∈
      𝓝 (QuotientGroup.mk' N 1) := by
    exact (QuotientGroup.isOpenMap_coe (N := N)).image_mem_nhds D.full
  simp only [map_one] at h
  apply Filter.mem_of_superset h
  rintro z ⟨g, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, rfl⟩

theorem quotient_continuous {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] :
    Continuous (quotientExp D N) := by
  exact (QuotientGroup.continuous_mk (N := N)).comp D.continuous_exp

theorem quotient_bracket {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (g : G ⧸ N) (x y : L) :
    quotientAdj D N hN g ⁅x, y⁆ = ⁅quotientAdj D N hN g x, quotientAdj D N hN g y⁆ := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N g
  exact D.bracket k x y

theorem quotient_exp_action {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (x v : L) :
    quotientAdj D N hN (quotientExp D N x) v = NormedSpace.exp (LinearMap.toContinuousLinearMap (toEnd ℂ L L x)) v := by
  exact D.adj_exp x v

theorem quotient_action_range {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) :
    Set.range (quotientAdj D N hN) = Set.range D.adj := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective N g
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨QuotientGroup.mk' N k, rfl⟩

theorem quotient_kernel {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) [PreconnectedSpace G] :
    (quotientAdj D N hN).ker = (Subgroup.center G).map (QuotientGroup.mk' N) := by
  ext q
  constructor
  · intro hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    change D.adj g = 1 at hq
    exact ⟨g, kernel_center D hq, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    change D.adj g = 1
    exact adjoint_center D hg

theorem quotient_injective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) [PreconnectedSpace G] :
    Function.Injective (quotientAdj D N hN) ↔ Subgroup.center G ≤ N := by
  constructor
  · intro hinj g hg
    apply (QuotientGroup.eq_one_iff (N := N) g).mp
    apply hinj
    rw [map_one]
    exact adjoint_center D hg
  · intro h
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    apply Subgroup.mem_bot.mpr
    apply (QuotientGroup.eq_one_iff (N := N) g).mpr
    apply h
    apply kernel_center D
    exact hq

end BMSZ.Counting.Analytic
