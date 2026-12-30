import CombUnipotent.Theory.JAMSCovarianceSpan

/-! # Diagonal integrals and uniform bounds on compact vector sets -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary MeasureTheory

/-- The diagonal of a single form integrated over the given set in the group. -/
def orbitIntegral {G : Type} [Group G] [MeasurableSpace G] (X : Action G)
    (μ : Measure G) (C : Set G) (B : Positive.Form X.V) (x : X.V) : ℝ :=
  ∫ g in C, (B (X.act g x) (X.act g x)).re ∂μ

/-- A fixed input exponent d, with m powers of the index on the left. -/
def CompactPowerBound {V : Type} [TopologicalSpace V] (I : ℕ → V → ℝ) (d m : ℕ) : Prop :=
  ∀ S : Set V, IsCompact S → ∃ A : ℝ, 0 ≤ A ∧
    ∀ (n : ℕ) (x : V), x ∈ S → ((n : ℝ) + 1) ^ m * I n x ≤ A * ((n : ℝ) + 1) ^ d

/-- Uniform rapid decay of the nonnegative integrals on every compact vector set. -/
def CompactRapidDecay {V : Type} [TopologicalSpace V] (I : ℕ → V → ℝ) : Prop :=
  ∀ m : ℕ, CompactPowerBound I 0 m

end BMSZ.Theory.Paper.JAMS
