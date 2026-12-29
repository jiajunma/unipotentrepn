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
