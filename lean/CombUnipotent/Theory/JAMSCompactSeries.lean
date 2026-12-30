import CombUnipotent.Theory.JAMSCompactWeightDecay
import CombUnipotent.Theory.JAMSWeakFormDerivative
import CombUnipotent.Theory.JAMSGroupVelocities
import CombUnipotent.Theory.JAMSUnitaryRealForm
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # The mixed orbit integral, its series and its finite sums -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary MeasureTheory

variable {G V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The mixed coefficient on a compact set, also used for the final compact average. -/
def meanPair [MeasurableSpace G] (μ : Measure G) (C : Set G) (A : G → V →L[ℂ] V)
    (B : Positive.Form V) (x y : V) : ℂ :=
  ∫ g in C, B (A g x) (A g y) ∂μ

/-- The candidate series on the given space. Summability is a separate assertion. -/
def seriesPair (B : ℕ → Positive.Form V) (x y : V) : ℂ :=
  ∑' n, B n x y

/-- Sum through level n, including the zeroth form. -/
def levelSum (B : ℕ → Positive.Form V) (n : ℕ) : Positive.Form V :=
  ∑ k ∈ Finset.range (n+1), B k

/-- The diagonal derivative of a finite sum in the direction of a linear operator. -/
def levelSlope (B : ℕ → Positive.Form V) (n : ℕ) (H : Module.End ℂ V) (x : V) : ℝ :=
  (levelSum B n (H x) x + levelSum B n x (H x)).re

/-- Invariance along every continuous one-parameter subgroup. -/
def FixedOnLines [Group G] [TopologicalSpace G] (X : Action G) (B : Positive.Form X.V) : Prop :=
  ∀ c : ℝ → G, OpenCell.Compact.Direction c →
    ∀ (t : ℝ) (x y : X.V), B (X.act (c t) x) (X.act (c t) y) = B x y

end BMSZ.Theory.Paper.JAMS
