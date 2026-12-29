import CombUnipotent.Howe.CenterSignatures
import CombUnipotent.Howe.WeylActualLifts
import CombUnipotent.Howe.CenterRows

/-!
# Przebinda transfer for the two weak representations

The invariant-center images agree without any rank inequality.
When the source rank is no larger, the substitution rule and
operator equality characterize each other. These statements apply
before introducing a history, a quotient or an orbit.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open Theory.GoodCoinvariant Theory.GoodParameter Theory.GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Howe.JointTest
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)
open BMSZ.Howe
attribute [local instance] Analysis.Symplectic.Two.model_poly Theory.GoodOscillator.separates
variable {s' : Kind} {z' : Orbit.Signs} {f' : RealForm D M s' z'}
    (u' : AtGroup f') (P : SchrödingerPair f.base f'.base)
    (hu : NormalizedChart u.harishChandra) (hv : NormalizedChart u'.harishChandra)
include hu hv

theorem real_lifts :
    Lifts f.center f'.center (u.realization.action (weak_left P))
      (u'.realization.action (weak_right P)) ∧
    Lifts f'.center f.center (u'.realization.action (weak_right P))
      (u.realization.action (weak_left P)) :=
  actual_lifts u.realization u'.realization P (indexed_center u hu) (indexed_center u' hv)

variable (hr : f'.base.sig.dim/2 ≤ f.base.sig.dim/2)
include hr

theorem real_transfer :
    Nonempty (Przebinda f.center f'.center (u.realization.action (weak_left P))
      (u'.realization.action (weak_right P))) :=
  ⟨(actual_tests u.harishChandra u'.harishChandra P hr hu hv).transfer hr
    (real_lifts u u' P hu hv).1⟩

theorem real_match (i : f.Z) (j : f'.Z) :
    u.realization.action (weak_left P) (f.center.incl i) =
      u'.realization.action (weak_right P) (f'.center.incl j) ↔
      Substitution f.center f'.center i j :=
  (actual_tests u.harishChandra u'.harishChandra P hr hu hv).lift_iff hr
    (real_lifts u u' P hu hv).1 i j

theorem real_transposed_match (a : Antipode f'.dirs) (i : f.Z) (j : f'.Z) :
    u.realization.action (weak_left P) (f.center.incl i) =
      u'.realization.action (weak_right P) (a.op (f'.center.incl j)) ↔
      Substitution f.center f'.center i j := by
  rw [u'.harishChandra.fixed a j]
  exact real_match u u' P hu hv hr i j

end BMSZ.Howe.CenterIndex
