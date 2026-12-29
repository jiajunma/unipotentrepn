import CombUnipotent.Analytic.CentralValue

/-! # Independence of neutral and principal triples -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- The principal exponential depends only on the orbit of the raising element. -/
theorem principal_independent {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] {p u v p' u' v' : L} (hp : PrincipalGenerators p)
    (t : Triple p u v) (s : Triple p' u' v') (hu : u' ∈ adjointOrbit D u) :
    neutralExp D p' = neutralExp D p := by
  exact (central_value_iff D t s hu (principal_central D hp)).mp rfl

/-- Counting v4, Remarks 2.5(ii), with a specified generating principal grading. -/
theorem independent {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p : L} (hp : PrincipalGenerators p) {h e f h' e' f' : L} (t : Triple h e f)
    (s : Triple h' e' f') (he : e' ∈ adjointOrbit D e) :
    AnalyticallyEven D p h ↔ AnalyticallyEven D p h' := by
  have hs : SemisimpleElement h := neutral_span t
  have hs' : SemisimpleElement h' := neutral_span s
  rw [analytic_equation D p hs, analytic_equation D p hs']
  exact central_value_iff D t s he (principal_central D hp)

theorem even_independent {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {h e f h' e' f' : L} (t : Triple h e f) (s : Triple h' e' f')
    (he : e' ∈ adjointOrbit D e) :
    EvenWeights h ↔ EvenWeights h' := by
  have hs : SemisimpleElement h := neutral_span t
  have hs' : SemisimpleElement h' := neutral_span s
  rw [← central_iff_even D hs, ← central_iff_even D hs']
  constructor
  · intro hz
    have eq := (central_value_iff D t s he hz).mp rfl
    rw [eq]
    exact hz
  · intro hz
    have eq := (central_value_iff D t s he hz).mpr rfl
    rw [eq]
    exact hz

end BMSZ.Counting.Analytic
