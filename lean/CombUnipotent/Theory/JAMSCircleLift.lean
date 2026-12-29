import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The compact rotation group associated with a periodic homomorphism -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open AddCircle MeasureTheory Set
open scoped Real

theorem periodic_circle_map (T : ℝ) [Fact (0 < T)] {A : Type*} [TopologicalSpace A] (f : ℝ → A)
    (hc : Continuous f) (hp : Function.Periodic f T) :
    Continuous (liftIco T 0 f) ∧ ∀ t : ℝ, liftIco T 0 f (t : AddCircle T) = f t := by
  constructor
  · apply AddCircle.liftIco_zero_continuous
    all_goals (first | exact hc.continuousOn | (simpa using hp 0) | (simpa using (hp 0).symm))
  · intro t
    exact liftIco_coe_apply_of_periodic hp 0 t

end BMSZ.Theory.Paper.JAMS.RankTwo
