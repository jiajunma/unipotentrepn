import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedComparison
import CombUnipotent.Theory.GoodIntegralCompactGraphFull

/-! # Left averages commute with every invariant derivative -/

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

open Directional.CompactJet

abbrev Word (R : ClassicalGroup) := List ↥{d : ℝ → R.G | Direction d}

def readJet (w : Word R) : testFunctions R.G →ₗ[ℂ] (R.G → ℂ) where
  toFun f := jet {d | Direction d} f.val w
  map_add' f g := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      funext x
      rw [jet,ih]
      exact ((jet_derivative (f := ⟨f.val,f.prop.2.continuous⟩) f.prop.2 w d x).add
        (jet_derivative (f := ⟨g.val,g.prop.2.continuous⟩) g.prop.2 w d x)).deriv
  map_smul' c f := by
    induction w with
    | nil => rfl
    | cons d w ih =>
      funext x
      rw [jet,ih]
      exact ((jet_derivative (f := ⟨f.val,f.prop.2.continuous⟩) f.prop.2 w d x).const_mul c).deriv

theorem readJet_continuous (f : testFunctions R.G) (w : Word R) :
    Continuous (readJet w f) :=
  jet_order (f := ⟨f.val,f.prop.2.continuous⟩) f.prop.2 w 0

theorem readJet_deriv (f : testFunctions R.G) (w : Word R)
    (d : ↥{d : ℝ → R.G | Direction d}) (x : R.G) :
    HasDerivAt (fun t ↦ readJet w f (x*d.val t)) (readJet (d::w) f x) 0 :=
  jet_derivative (f := ⟨f.val,f.prop.2.continuous⟩) f.prop.2 w d x

theorem readJet_support (f : testFunctions R.G) (w : Word R) :
    HasCompactSupport (readJet w f) := by
  induction w with
  | nil => exact f.prop.1
  | cons d w ih => exact compact_derivative ih d.prop (readJet_deriv f w d)

attribute [local instance] locally σfinite

theorem readJet_average (f : testFunctions R.G) (w : Word R)
    {κ : R.native.K → ℂ} (hk : Continuous κ) (hf : FiniteKernel κ) :
    readJet w (restrict R ⟨_,left_average f.prop hk hf⟩) =
      average R.dk R.native.K.subtype κ (readJet w f) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    funext x
    have h := readJet_deriv (restrict R ⟨_,left_average f.prop hk hf⟩) w d x
    rw [ih] at h
    exact h.unique (derivative R.dk continuous_subtypeVal.isProperMap hk
      (readJet_continuous f w) (readJet_support f w) d.prop (readJet_continuous f (d::w))
      (readJet_deriv f w d) x)

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
