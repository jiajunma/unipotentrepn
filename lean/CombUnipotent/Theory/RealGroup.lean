import CombUnipotent.Analysis.Double

/-! # Structural inputs for a real group in §§6 and 7 -/

noncomputable section
namespace BMSZ.Theory
open Analysis MeasureTheory

/-- The Haar normalization is absorbed into J. The coordinate tuple is
ordered on the chamber. J is extended by zero and Ξ by its majorant
off the chamber, as in the radial estimates. -/
structure RealGroup where
  kind : Kind
  dim : ℕ
  rank : ℕ
  G : Type
  [group : Group G]
  [meas : MeasurableSpace G]
  haar : Measure G
  coord : G → Coord rank
  J : Coord rank → ℝ
  xi : Coord rank → ℝ

attribute [instance] RealGroup.group RealGroup.meas

namespace RealGroup
variable (R : RealGroup)

/-- Cartan integration for positive radial functions. The coordinate map
here is fixed in advance, also in the nonradial coefficient bounds. -/
def CartanFormula : Prop :=
  Measurable R.J ∧ ∀ (f : Coord R.rank → ℝ), Measurable f → (∀ t, 0 ≤ f t) →
    (∫⁻ g, ENNReal.ofReal (f (R.coord g)) ∂R.haar) = ∫⁻ t, ENNReal.ofReal (f t * R.J t)

/-- Jacobian estimate in the fixed Haar normalization. -/
def JacobianBound : Prop :=
  Nonempty (Density R.kind.alpha R.kind.beta (R.kind.nu R.dim) R.J)

/-- Harish-Chandra bounds, with both constants and the polynomial degree
existentially quantified. -/
def HarishChandra : Prop :=
  Nonempty (HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) R.xi)

def cartanOf (h : R.CartanFormula) : Cartan R.haar R.J := ⟨R.coord,h.1,h.2⟩

end RealGroup
end BMSZ.Theory
