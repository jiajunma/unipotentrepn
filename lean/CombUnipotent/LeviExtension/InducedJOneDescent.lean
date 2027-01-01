import CombUnipotent.LeviExtension.InducedJOneLiftOne
import CombUnipotent.LeviExtension.InducedJOneLiftMul
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Trivial action of the full quotient kernel gives the Levi law for every lift. -/
theorem leviLaw_of_inducing_quotient (S : Sections D X Y) {L : Type} [Group L] (π : H →* L) (q : Q →* L) (hs : ∀ p, π (S.levi p) = q p) (hker : ∀ u : H, π u = 1 → ∀ x : X.V, X.act u x = x) : LeviLaw S := by
  refine { one := ?_, mul := ?_ }
  · intro x
    exact inducing_lift_one S π q hs hker x
  · intro p r x
    exact inducing_lift_mul S π q hs hker p r x

end BMSZ.Theory.LeviExtension
