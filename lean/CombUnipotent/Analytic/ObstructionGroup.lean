import CombUnipotent.Analytic.CentralQuotient

/-! # A cyclic obstruction independent of the represented even triple -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem defect_bot_criterion {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p : L) {h : L} (hs : SemisimpleElement h) :
    defectGroup D p h = ⊥ ↔ AnalyticallyEven D p h := by
  rw [analytic_equation D p hs]
  simp [defectGroup, Subgroup.closure_eq_bot_iff, Set.singleton_subset_iff,
    neutralDefect, mul_inv_eq_one]

theorem defect_le_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) (he : EvenWeights h) :
    defectGroup D p h ≤ Subgroup.center G := by
  rw [defectGroup, Subgroup.closure_le]
  exact Set.singleton_subset_iff.mpr (even_obstruction D hp t he).1

theorem defect_zpow_mem {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h : L) {x : G} :
    x ∈ defectGroup D p h ↔ ∃ n : ℤ, x = neutralDefect D p h ^ n := by
  unfold defectGroup
  rw [Subgroup.mem_closure_singleton]
  exact exists_congr fun _ => eq_comm

theorem defect_group_map {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p h : L) :
    Subgroup.map φ (defectGroup D p h) = defectGroup E (A p) (A h) := by
  have hgen : φ (neutralDefect D p h) = neutralDefect E (A p) (A h) := by
    simp only [ExpCompatible] at hc
    simp only [neutralDefect, neutralExp, map_mul, map_inv, hc, _root_.map_smul]
  unfold defectGroup
  first
  | rw [MonoidHom.map_closure, Set.image_singleton, hgen]
  | rw [Subgroup.map_closure, Set.image_singleton, hgen]
  | apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le, Set.singleton_subset_iff]
      exact Subgroup.subset_closure (Set.mem_singleton (neutralDefect E (A p) (A h)))
    · rw [Subgroup.closure_le, Set.singleton_subset_iff, ← hgen]
      exact Set.mem_image_of_mem φ (Subgroup.subset_closure (Set.mem_singleton (neutralDefect D p h)))

theorem defect_meet {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (S : Set (Subgroup G)) (p h : L) :
    killsDefect D (sInf S) p h ↔ ∀ N ∈ S, killsDefect D N p h := by
  simp only [killsDefect, Subgroup.mem_sInf]

theorem defect_downstairs {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) [PreconnectedSpace G] {p h : L} (hp : PrincipalGenerators p)
    (hk : killsDefect D N p h) :
    EvenWeights h := by
  apply even_of_fixed D
  apply adjoint_center D
  have hcenter : neutralDefect D p h ∈ Subgroup.center G := hN hk
  have hp_center : neutralExp D p ∈ Subgroup.center G := principal_central D hp
  have hprod : neutralDefect D p h * neutralExp D p ∈ Subgroup.center G :=
    (Subgroup.center G).mul_mem hcenter hp_center
  have heq : neutralDefect D p h * neutralExp D p = neutralExp D h := by
    rw [neutralDefect, mul_assoc, inv_mul_cancel, mul_one]
  rwa [heq] at hprod

theorem defect_same_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {h e f h' e' f' : L} (t : Triple h e f) (s : Triple h' e' f')
    (he : e' ∈ adjointOrbit D e) (hw : EvenWeights h) (p : L) :
    defectGroup D p h' = defectGroup D p h := by
  have hs : SemisimpleElement h := neutral_span t
  have hz : neutralExp D h ∈ Subgroup.center G :=
    (central_iff_even D hs).mpr hw
  have heq : neutralExp D h' = neutralExp D h :=
    (central_value_iff D t s he hz).mp rfl
  unfold defectGroup neutralDefect
  rw [heq]

end BMSZ.Counting.Analytic
