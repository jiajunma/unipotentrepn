import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The action is constant on fibers of a quotient with trivial kernel action. -/
theorem inducing_action_equal_of_project (X : Action H) {L : Type} [Group L] (π : H →* L) (hker : ∀ u : H, π u = 1 → ∀ x : X.V, X.act u x = x) (u v : H) (e : π u = π v) (x : X.V) : X.act u x = X.act v x := by
  have hπ : π (v⁻¹ * u) = 1 := by
    simp [map_mul, e]
  have hact : X.act (v⁻¹ * u) x = x := hker _ hπ x
  calc
    X.act u x = X.act (v * (v⁻¹ * u)) x := by simp
    _ = X.act v (X.act (v⁻¹ * u) x) := by
      rw [map_mul, Module.End.mul_apply]
    _ = X.act v x := by rw [hact]

end BMSZ.Theory.LeviExtension
