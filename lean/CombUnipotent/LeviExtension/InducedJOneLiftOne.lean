import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A lift of the identity acts as one on every inducing vector. -/
theorem inducing_lift_one (S : Sections D X Y) {L : Type} [Group L] (π : H →* L) (q : Q →* L) (hs : ∀ p, π (S.levi p) = q p) (hker : ∀ u : H, π u = 1 → ∀ x : X.V, X.act u x = x) (x : X.V) : X.act (S.levi 1) x = x := by
  apply hker (S.levi 1)
  rw [hs 1, map_one]

end BMSZ.Theory.LeviExtension
