import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperDirect

/-! # Lower compact tests on the coinvariants without simplicity -/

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
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (r : Lower P.xs)

theorem lower_lift (χ : P.R.native.K →* ℂ) (ht : Continuous χ) {v : Z.space r}
    (hn : v ≠ 0) (he : ∀ a : P.R.native.K, SiegelResidual.row Z r a.val v = χ a • v) :
    ∃ w : Model (Z.n r), w ≠ 0 ∧
      (∀ u : (Z.H r).native.K, Symplectic.source (Z.d r).ambient u.val w = w) ∧
      ∀ a : P.R.native.K, (Symplectic.target (Z.d r).ambient).act a.val w = χ a • w := by
  obtain ⟨w,hw,hs,ha⟩ := SiegelTypes.lift (Z.d r) (UnitaryCharacter.trivial _) χ ht hn
    (fun a ↦ (one_smul ℂ _).trans (he a))
  exact ⟨w,hw,hs,fun a ↦ (one_smul ℂ _).symm.trans (ha a)⟩

variable (h : SiegelTypes.Smaller P Z)
include h

theorem lower_zero (j : Lower P.xs) (hne : r ≠ j) (v : Z.space r)
    (he : ∀ a : P.R.native.K, SiegelResidual.row Z r a.val v = SiegelResidual.lower Z j a • v) :
    v = 0 := by
  by_contra hn
  obtain ⟨w,hw,hs,ha⟩ := lower_lift P Z r _ (lower_cont Z j) hn he
  exact hne ((h r w hw hs).1 j ha)

set_option maxHeartbeats 480000 in
theorem opposite_zero (i : Cases P.s P.xs) (v : Z.space r)
    (he : ∀ a : P.R.native.K, SiegelResidual.row Z r a.val v =
      reciprocal (weight P.family i) a • v) : v = 0 := by
  by_contra hn
  obtain ⟨w,hw,hs,ha⟩ := lower_lift P Z r (reciprocal (weight P.family i))
    ((regular P.family i).comp continuous_inv) hn he
  exact (h r w hw hs).2 i ha

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
