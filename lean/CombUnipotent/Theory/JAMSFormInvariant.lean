import CombUnipotent.Theory.JAMSQuadraticConjugation

/-! # The quadratic element in the invariant algebra of the full group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem form_quadratic_fixed {f : Family} {n : ℕ} (hc : classicalSize f n) :
    formQuadratic hc ∈ f.invariants n := by
  intro g
  rw [quadratic_full_action hc g]
  exact quadratic_conjugation (skewLift hc) g.val

end BMSZ.Theory.Paper.JAMS.Family
