import CombUnipotent.Theory.JAMSMassCutoff
import CombUnipotent.Theory.JAMSMassOperators
import CombUnipotent.Theory.JAMSMatrixFlow

/-! # The orbit coefficients and the two measured directions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary RankTwo Filter Topology

variable {G V : Type} [AddCommGroup V] [Module ℂ V]

/-- The nonnegative diagonal when the form is positive. -/
def massDiagonal (B : Positive.Form V) (u : G → V) (g : G) : ℝ :=
  (B (u g) (u g)).re

/-- The coefficient whose real and imaginary parts are differentiated. -/
def massMixed (B : Positive.Form V) (F : Module.End ℂ V) (u : G → V) (g : G) : ℂ :=
  B (u g) (F (u g))

/-- The product rule for the mixed coefficient in direction H. -/
def massVelocity (B : Positive.Form V) (F H : Module.End ℂ V) (u : G → V) (g : G) : ℂ :=
  B (H (u g)) (F (u g)) + B (u g) (F (H (u g)))

/-- The weak derivative and the relative estimate refer to the same one-parameter group. -/
def MassLine [Group G] [TopologicalSpace G] (X : Action G) (w : G → ℝ) (C : ℝ)
    (H : Module.End ℂ X.V) : Prop :=
  ∃ h : ℝ → G, OpenCell.Compact.Direction h ∧ WeakFlow (fun t ↦ operators X (h t)) H ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g, |w (h t * g) - w g| ≤ C * |t| * w g

end BMSZ.Theory.Paper.JAMS
