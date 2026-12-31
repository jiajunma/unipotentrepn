import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedCanonicalTrace

/-! # The comparison without a separately prescribed trace distribution -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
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
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Ordinary
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

/-- The remaining analytic bound concerns only the explicitly given
finite-dimensional traces of left compact-finite test operators. -/
def TraceBounds (R : ClassicalGroup) : Prop :=
  ∀ (A : Theory.Action R.G) (a : Admitted R A), A.Simple → FiniteBound (trace a)

theorem TraceBounds.independent (h : TraceBounds R)
    (hi : (canonical R).space.Independent) : (characters R).Independent := by
  intro I π a s e
  apply TraceDistribution.independent_on π a s e (canonical R) _ hi
  intro i
  have q : BoundedCharacter R (π i) := ⟨a i,h _ (a i) (s i)⟩
  exact ⟨q,canonical_distribution q⟩

theorem TraceBounds.independent_iff (h : TraceBounds R) :
    (characters R).Independent ↔ (canonical R).space.Independent :=
  ⟨canonical_independent,h.independent⟩

variable {D : LocalData}

theorem TraceBounds.of_distributions (h : distributionFamilies D R) : TraceBounds R := by
  intro A a s
  obtain ⟨X,_,q⟩ := h {A} (Set.finite_singleton _)
    (by rintro _ ⟨⟩; exact ⟨a,s⟩)
  exact (boundedCharacter_iff a).mpr ⟨X,(q A rfl).2⟩

theorem TraceBounds.distributions (h : TraceBounds R)
    (r : (canonical R).space ∈ D.characters R.G) : distributionFamilies D R := by
  intro S _ hs
  refine ⟨canonical R,r,fun A ha ↦ ?_⟩
  have q : BoundedCharacter R A := ⟨(hs A ha).1,h A (hs A ha).1 (hs A ha).2⟩
  exact ⟨q,canonical_distribution q⟩

theorem support_of_canonical
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (S : Set ClassicalGroup)
    (h : ∀ R ∈ S, TraceBounds R)
    (r : ∀ R ∈ S, (canonical R).space ∈ D.characters R.G) :
    Fact (LocalData.CharacterIndependentOn (support S)) :=
  support_of_distributions (D := D) S fun R hR ↦ (h R hR).distributions (r R hR)

theorem comparison_of_canonical (h : TraceBounds P.R)
    (hi : (canonical P.R).space.Independent)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  comparison_of_independent P (h.independent hi) t

theorem closed_upper_of_canonical (h : TraceBounds P.R)
    (hi : (canonical P.R).space.Independent) : ClosedSum P.factors :=
  closed_upper_of_independent P (h.independent hi)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
