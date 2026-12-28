import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedExtend

/-! # The canonical distribution character on its natural domain -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

/-- The class on which the compact-finite trace defines a distribution. -/
def BoundedCharacter (R : ClassicalGroup) (A : Theory.Action R.G) : Prop :=
  ∃ a : Admitted R A, FiniteBound (trace a)

def canonical (R : ClassicalGroup) : ClassicalTests R.G where
  cw := {A | BoundedCharacter R A}
  trace A := if h : BoundedCharacter R A then h.choose_spec.extend else 0

theorem canonical_trace (a : Admitted R A) (h : FiniteBound (trace a)) :
    (canonical R).trace A = h.extend := by
  have hA : BoundedCharacter R A := ⟨a,h⟩
  exact dite_eq_left hA

theorem canonical_distribution (h : BoundedCharacter R A) :
    TraceDistribution (R := R) (canonical R) A := by
  obtain ⟨a,h⟩ := h
  constructor
  · rw [canonical_trace a h]
    exact h.extend_bounded
  intro φ L
  rw [canonical_trace a h]
  have he : h.extend (restrict R φ) = trace a φ := DFunLike.congr_fun h.extend_restrict φ
  rw [he,L.unique (evaluation a φ) a.1]
  rfl

theorem TraceDistribution.boundedCharacter {X : ClassicalTests R.G}
    (h : TraceDistribution (R := R) X A) (a : Admitted R A) : BoundedCharacter R A := by
  have q : (X.trace A).comp (restrict R) = trace a :=
    (h.restrict_eq a).trans (trace_of a)
  exact ⟨a,q ▸ h.bounded.finiteBound⟩

theorem TraceDistribution.canonical_eq {X : ClassicalTests R.G}
    (h : TraceDistribution (R := R) X A) (a : Admitted R A) :
    (canonical R).trace A = X.trace A :=
  (canonical_distribution (h.boundedCharacter a)).unique h a

theorem boundedCharacter_iff (a : Admitted R A) :
    FiniteBound (trace a) ↔ ∃ X, TraceDistribution (R := R) X A := by
  constructor
  · exact fun h ↦ ⟨canonical R,canonical_distribution ⟨a,h⟩⟩
  rintro ⟨X,h⟩
  exact (h.boundedCharacter a).choose_spec

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
