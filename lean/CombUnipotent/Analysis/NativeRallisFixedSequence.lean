import CombUnipotent.Analysis.NativeRallisFixedLower

/-! # Scalar maps on the actual upper and lower representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

open OscillatorChoice.Rallis Family Family.SiegelFactors
open StarExact StarExact.IntegralTests QuotientDual Topology
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

namespace Fixed
variable (Z : Fixed s xs q A U R)

abbrev series : Characters s → Sections R := Z.refFactors.series

theorem direct (hs : s ≠ .Cstar) :
    ∃ e : (∀ i, Z.family.space i) ≃L[ℂ] (∀ j, (Z.series j).X),
      ∀ g x, e (piAct Z.family.action g x) =
        piAct (fun j a ↦ (Z.series j).τ a) g (e x) :=
  RallisRange.direct Z.refProblem (decomposition Z.refProblem).1 hs

abbrev middle := Z.series (SiegelFactors.first s)

/-- The smaller terms use signatures of size two less, also at the
zero-dimensional endpoint. All arrows are maps for the fixed large group. -/
theorem strict (hc : s = .Cstar) :
    ∃ (f : (∀ i, Z.family.space i) →L[ℂ] Z.middle.X)
      (p : Z.middle.X →L[ℂ] (∀ j, (Z.lower hc).space j)),
      IsClosedEmbedding f ∧
      (∀ g x, f (piAct Z.family.action g x) = Z.middle.τ g (f x)) ∧
      Function.Surjective p ∧ IsOpenMap p ∧ p.ker = f.range ∧
      (∀ g y, p (Z.middle.τ g y) = (Z.lower hc).action g (p y)) ∧
      ∃ e : (Z.middle.X ⧸ f.range) ≃L[ℂ] (∀ j, (Z.lower hc).space j),
        ∀ y, e (f.range.mkQ y) = p y :=
  (decomposition Z.refProblem).2 hc

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
