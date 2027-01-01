import CombUnipotent.LeviExtension.InducedJOneFiber
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Any lift of a product agrees as operator with the product of lifts. -/
theorem inducing_lift_mul (S : Sections D X Y) {L : Type} [Group L] (π : H →* L) (q : Q →* L) (hs : ∀ p, π (S.levi p) = q p) (hker : ∀ u : H, π u = 1 → ∀ x : X.V, X.act u x = x) (p r : Q) (x : X.V) : X.act (S.levi (p*r)) x = X.act (S.levi p) (X.act (S.levi r) x) := by
  have e : π (S.levi (p * r)) = π (S.levi p * S.levi r) := by
    calc
      π (S.levi (p * r)) = q (p * r) := hs (p * r)
      _ = q p * q r := map_mul q p r
      _ = π (S.levi p) * π (S.levi r) := by rw [hs p, hs r]
      _ = π (S.levi p * S.levi r) := (map_mul π (S.levi p) (S.levi r)).symm
  calc
    X.act (S.levi (p * r)) x = X.act (S.levi p * S.levi r) x :=
      inducing_action_equal_of_project X π hker _ _ e x
    _ = X.act (S.levi p) (X.act (S.levi r) x) := by
      rw [map_mul]
      rfl

end BMSZ.Theory.LeviExtension
