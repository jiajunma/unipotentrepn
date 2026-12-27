import CombUnipotent.Analysis.IntegralTenFirst

/-! # The determinant factors of the representation and cycle recursions -/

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

variable {xs : DualPart} {p : Paint (x :: xs)}

def OrthogonalSign (S : Stage) : Prop := S.sig.kind = .B ∨ S.sig.kind = .D

/-- Tensoring by an orthogonal character acts on the marked cycle
through its compact restriction. -/
structure CharacterLaw (S : Stage) : Prop where
  det : OrthogonalSign S → ∀ χ : UnitaryCharacter S.G, (∀ g, χ.val g = S.det g) →
    CharacterAction S χ (linearTwist (-1) (-1))
  grade : OrthogonalSign S → ∀ χ : UnitaryCharacter S.G,
    (∀ g : S.native.K, χ.val g = S.negativeDet g) →
    CharacterAction S χ (linearTwist 1 (-1))

namespace Theta

structure Characters (T : Theta S X x) (p : Paint (x :: xs)) : Prop where
  before_one : p.before = false → T.before = UnitaryCharacter.trivial A.G
  after_one : p.after = false → T.after = UnitaryCharacter.trivial S.G
  before_det : p.before = true → ∀ g, T.before.val g = A.det g
  after_det : p.after = true → ∀ g : S.native.K, T.after.val g = S.negativeDet g

theorem Characters.actions {T : Theta S X x} (c : T.Characters p)
    (s : p.Realizes S) (a : p.tail.Realizes A) (hn : 2 ≤ S.sig.dim)
    (d : CharacterLaw A) (e : CharacterLaw S) : T.Twists (p.program s a hn) := by
  have ht := p.twists s a hn
  refine ⟨by rw [ht.1]; exact c.before_one,by rw [ht.2]; exact c.after_one,?_,?_⟩
  · intro h
    refine d.det ?_ T.before (c.before_det (ht.1 ▸ h))
    unfold OrthogonalSign
    rw [T.descent.dual]
    rcases (p.program s a hn).pre h with h|h <;> simp [h,Kind.dual]
  · intro h
    exact e.grade ((p.program s a hn).post h) T.after (c.after_det (ht.2 ▸ h))

/-- Separate the zero-dimensional and general representation-theoretic
data at one step. Both use the same full quotient from (3.16). -/
structure RowData (T : Theta S X x) {p : Paint (x :: xs)} (s : p.Realizes S)
    (a : p.tail.Realizes A) : Prop where
  characters : T.Characters p
  small : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (Origin S)
  large : ∀ hn : 2 ≤ S.sig.dim, CharacterLaw A ∧ CharacterLaw S ∧ Nonempty T.Theory ∧
    T.ComparisonData (p.program s a hn)

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
