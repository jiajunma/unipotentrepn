import CombUnipotent.Analytic.GradingEquivalence
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.TripleComparison
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.ObstructionGroup

/-! # Central, spectral and intersection tests for the neutral obstruction -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem principal_defect_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p p' u u' v v' h h' e e' f f' : L} (hp : PrincipalGenerators p) (t : Triple p u v)
    (s : Triple p' u' v') (hu : u' ∈ adjointOrbit D u) (r : Triple h e f) (r' : Triple h' e' f')
    (he : e' ∈ adjointOrbit D e) (hw : EvenWeights h) :
    defectGroup D p' h' = defectGroup D p h := by
  calc
    defectGroup D p' h' = defectGroup D p' h := defect_same_orbit D r r' he hw p'
    _ = defectGroup D p h := by
      unfold defectGroup
      rw [defect_choice D hp t s hu h]

theorem kernel_lift_intersection {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) (S : Set (Subgroup G)) (hs : sInf S = ⊥)
    (p : L) {h : L} (hh : SemisimpleElement h) :
    AnalyticallyEven D p h ↔ ∀ N ∈ S, killsDefect D N p h := by
  rw [← defect_meet D S p h, hs, analytic_equation D p hh]
  unfold killsDefect neutralDefect
  rw [Subgroup.mem_bot, mul_inv_eq_one]

theorem central_kernel_spectrum {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) :
    EvenWeights h ↔ ∃ N : Subgroup G, N ≤ Subgroup.center G ∧ killsDefect D N p h := by
  have hc := defect_central_iff D (p := p) (h := h) hp
    (show SemisimpleElement h from neutral_span t)
  constructor
  · intro he
    refine ⟨Subgroup.center G, le_rfl, ?_⟩
    unfold killsDefect
    exact hc.mpr he
  · rintro ⟨N, hN, hk⟩
    unfold killsDefect at hk
    exact hc.mp (hN hk)

theorem defect_detection {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p h e f : L} (hp : PrincipalGenerators p)
    (t : Triple h e f) :
    EvenWeights h ↔ D.adj (neutralDefect D p h) = 1 := by
  rw [principal_even_criterion D hp h]
  exact ⟨fixed_of_even D (show SemisimpleElement h from neutral_span t), even_of_fixed D⟩

theorem defect_order_bound {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) :
    D.adj (neutralDefect D p h) ^ 2 = 1 := by
  rw [← map_pow]
  exact adjoint_center D (defect_square_central D hp t)

theorem defect_nontrivial_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) :
    ¬ AnalyticOrbit D p O ↔ defectGroup D p h ≠ ⊥ := by
  rw [analytic_orbit_spec D hp r, ne_eq,
    defect_bot_criterion D p (show SemisimpleElement h from neutral_span r.1)]

theorem odd_orbit_obstruction {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G] {p : L}
    (hp : PrincipalGenerators p) {O : Set L} {h e f : L} (r : Represents D O h e f)
    (ho : ¬ EvenOrbit D O) (N : Subgroup G) (hn : N ≤ Subgroup.center G) :
    ¬ killsDefect D N p h := by
  intro hk
  exact ho ⟨h, e, f, r, (defect_central_iff D hp
    (show SemisimpleElement h from neutral_span r.1)).mp (hn hk)⟩

end BMSZ.Counting.Analytic
