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

theorem quotient_orbit_range {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (e : L) :
    Set.range (fun g : G ⧸ N => quotientAdj D N hN g e) = adjointOrbit D e := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk' N g, rfl⟩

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

theorem neutral_lift_central {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [PreconnectedSpace G] (N : Subgroup G) [N.Normal] (g : G)
    (hz : QuotientGroup.mk' N g ∈ Subgroup.center (G ⧸ N)) (hd : IsDiscrete (N : Set G)) :
    g ∈ Subgroup.center G := by
  have hmem : ∀ y : G, y * g * y⁻¹ * g⁻¹ ∈ N := by
    intro y
    have hcomm :
        QuotientGroup.mk' N y * QuotientGroup.mk' N g =
          QuotientGroup.mk' N g * QuotientGroup.mk' N y := by
      have h := Subgroup.mem_center_iff.mp hz (QuotientGroup.mk' N y)
      first | exact h | exact h.symm
    rw [← QuotientGroup.eq_one_iff (N := N)]
    change QuotientGroup.mk' N (y * g * y⁻¹ * g⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_inv_eq_one]
    rw [hcomm]
    simp [mul_assoc]
  have hc : Continuous (fun y : G => y * g * y⁻¹ * g⁻¹) := by
    fun_prop
  have hsub : Set.range (fun y : G => y * g * y⁻¹ * g⁻¹) ⊆ (N : Set G) := by
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact hmem y
  have hdis : IsDiscrete (Set.range (fun y : G => y * g * y⁻¹ * g⁻¹)) := hd.mono hsub
  have hrange : (Set.range (fun y : G => y * g * y⁻¹ * g⁻¹)).Subsingleton :=
    (isPreconnected_range hc).isDiscrete_iff_subsingleton.mp hdis
  have hcomm1 : ∀ y : G, y * g * y⁻¹ * g⁻¹ = 1 := by
    intro y
    have heq : y * g * y⁻¹ * g⁻¹ = (1 : G) * g * (1 : G)⁻¹ * g⁻¹ :=
      hrange (Set.mem_range_self y) (Set.mem_range_self (1 : G))
    simpa using heq
  rw [Subgroup.mem_center_iff]
  intro y
  have hyg : y * g * y⁻¹ = g := mul_inv_eq_one.mp (hcomm1 y)
  have hyg' : y * g = g * y := by
    simpa [mul_assoc] using congrArg (fun z : G => z * y) hyg
  first | exact hyg' | exact hyg'.symm

end BMSZ.Counting.Analytic
