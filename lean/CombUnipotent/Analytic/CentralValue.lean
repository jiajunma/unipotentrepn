import CombUnipotent.Analytic.Consequences

/-! # Independence of a prescribed central exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- Any prescribed central value of the exponential is invariant under a change of triple. -/
theorem central_value_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [T2Space G] {h e f h' e' f' : L} (t : Triple h e f)
    (s : Triple h' e' f') (he : e' ∈ adjointOrbit D e) {z : G} (hz : z ∈ Subgroup.center G) :
    neutralExp D h = z ↔ neutralExp D h' = z := by
  obtain ⟨g, rfl⟩ := he
  have t' : Triple (D.adj g h) (D.adj g e) (D.adj g f) :=
    triple_transport (D.adj g) (D.bracket g) t
  rw [← neutral_central_transport D g h hz]
  constructor
  · intro hfix
    have hlim := central_limit D (fun n : ℕ => D.exp (-(n : ℂ) • h'))
      (neutral_limit D s t') (show neutralExp D (D.adj g h) ∈ Subgroup.center G by rw [hfix]; exact hz)
    exact hlim.trans hfix
  · intro hfix
    have hlim := central_limit D (fun n : ℕ => D.exp (-(n : ℂ) • D.adj g h))
      (neutral_limit D t' s) (show neutralExp D h' ∈ Subgroup.center G by rw [hfix]; exact hz)
    exact hlim.trans hfix

end BMSZ.Counting.Analytic
