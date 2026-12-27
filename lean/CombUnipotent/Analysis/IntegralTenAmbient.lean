import CombUnipotent.Analysis.IntegralTenDoubling
import CombUnipotent.Analysis.IntegralTenCanonical

/-! # The actual first integral in the simultaneous comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}
namespace Theta
variable (T : Theta S X x)

variable (P : Program S A)

/-- Fix the two characters of (3.16). The sign action on cycles is only
needed when the corresponding factor actually occurs. -/
structure Twists : Prop where
  before_one : P.before = false → T.before = UnitaryCharacter.trivial A.G
  after_one : P.after = false → T.after = UnitaryCharacter.trivial S.G
  before_det : P.before = true → CharacterAction A T.before (linearTwist (-1) (-1))
  after_det : P.after = true → CharacterAction S T.after (linearTwist 1 (-1))

variable {T P}

theorem Twists.input (h : T.Twists P) : CharacterAction A T.before (inputMap P.before) := by
  cases he : P.before
  · rw [h.before_one he]
    exact trivial_action
  · exact h.before_det he

theorem Twists.output (h : T.Twists P) : CharacterAction S T.after (outputMap P.after) := by
  cases he : P.after
  · rw [h.after_one he]
    exact trivial_action
  · exact h.after_det he

theorem Twists.cycle (h : T.Twists P) (r : Result X) :
    A.cycles.has T.input (SectionTen.source A.cycle P.before) := by
  rw [← input_eq]
  exact h.input r.cycle

variable (T P)

/-- Identify the first real form in the two-step argument. The cycle of
the full lift and the cycle of the quotient are read separately. -/
structure Ambient (b : Witness X) where
  first : Signs × Bool → Three
  second : Signs × Bool → Three
  comparison : Doubling A.dg X.π b.pair S.sig.kind P.orbit A.signs A.cycle first second
  matrix : T.Integral b
  full : S.cycles.has (Symplectic.full T.Ω T.input) (first P.index).full
  integral : S.cycles.has ((Symplectic.target T.Ω).onQuotient matrix.matrix)
    (first P.index).integral

variable {T P} {b : Witness X}

theorem Ambient.read (a : T.Ambient P b) (h : T.Twists P) (I : T.Integral b) :
    Reads T I P a.first :=
  a.matrix.read I ⟨h.input,h.output,a.full,a.integral⟩

def Ambient.matching (a : T.Ambient P b) (h : T.Twists P) (I : T.Integral b) :
    T.Matching b I :=
  (a.read h I).matching (a.comparison.equalities P.setup P.member)

theorem Ambient.advance (a : T.Ambient P b) (h : T.Twists P)
    (d : T.Theory) (hp : Predecessor A) (r : Result X) :
    Result T.rep ∧ ∀ I : T.Integral b, T.Identifies I := by
  have step (I : T.Integral b) := T.induction_step d hp r (a.matching h I)
  exact ⟨(step a.matrix).1, fun I ↦ (step I).2⟩

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
