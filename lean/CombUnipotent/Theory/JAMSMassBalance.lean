import CombUnipotent.Theory.JAMSMassOrbit
import CombUnipotent.Theory.JAMSMassCombination

/-! # The derivative after absorption of one diagonal term -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis MeasureTheory

variable {G V : Type} [AddCommGroup V] [Module ℂ V]

/-- Combine the two real derivatives and subtract a copy of the lowered diagonal. -/
def massDifference (N : ℝ) (B : Positive.Form V) (R F : Module.End ℂ V)
    (u : G → V) (g : G) : ℝ :=
  N * ((massVelocity B F (R+F) u g).re +
    (massVelocity B F (Complex.I • (R-F)) u g).im) - massDiagonal B (F ∘ u) g

/-- The mass with an arbitrary weight, used with both the positive weight and its cutoffs. -/
def massTotal [MeasurableSpace G] (μ : Measure G) (s : G → ℝ)
    (B : Positive.Form V) (u : G → V) : ℝ :=
  ∫ g, s g ^ 2 * massDiagonal B u g ∂μ

/-- Integrability of the diagonal with the same weight as in the mass. -/
def MassFinite [MeasurableSpace G] (μ : Measure G) (s : G → ℝ)
    (B : Positive.Form V) (u : G → V) : Prop :=
  Integrable (fun g ↦ s g ^ 2 * massDiagonal B u g) μ

end BMSZ.Theory.Paper.JAMS
