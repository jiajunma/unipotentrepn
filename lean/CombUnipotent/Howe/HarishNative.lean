import CombUnipotent.Howe.HarishIndex

/-! # Standard charts and the character of the native full smooth lift -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS

abbrev DefiningBasis (S : ClassicalGroup) :=
  Adaptation S.space S.sig.dim (family S.sig.kind)

abbrev invariantElements (S : ClassicalGroup) :=
  ↥((family S.sig.kind).invariants S.sig.dim)

variable {S : ClassicalGroup} (d : S.CoverData) (b : DefiningBasis S)

def definingCenter : centerAt d (invariantElements S) :=
  matrixIndex (nativeModel d) b (Family.signature_classicalSize S.sig)

def definingHarish : (nativeModel d).HarishChandra (definingCenter d b) :=
  matrixHarish (nativeModel d) b (Family.signature_classicalSize S.sig)

theorem defining_standard : StandardCenter (definingHarish d b) :=
  matrixHarish_standard (nativeModel d) b (Family.signature_classicalSize S.sig) rfl

theorem native_charts : StandardCharts := by
  intro s z _
  let a : DefiningBasis (groupAt s z) := (standard_basis (signature s z)).some
  exact ⟨_,definingCenter (cover s z) a,definingHarish (cover s z) a,
    defining_standard (cover s z) a⟩

variable {ys : DualPart} (p : Paint ys) (P : Choices)
  (a : DefiningBasis (groupAt p.kind p.sign))

/-- The final basis may be specified independently of all previous groups. -/
theorem native_history :
    AlongCenters p (definingHarish (atCover p) a) :=
  standard_history native_charts p (defining_standard _ a)

theorem native_character :
    Infinitesimal (rowDiff P p) (definingCenter (atCover p) a).incl
      ((definingCenter (atCover p) a).character ys) :=
  history_character p P _ (native_history p a)

theorem native_quotient_character {Y : Action (groupAt p.kind p.sign).G}
    (q : (row_rep P p).Quotient Y) :
    Infinitesimal (actionDiff (atCover p) (quotient_smooth p P q))
      (definingCenter (atCover p) a).incl ((definingCenter (atCover p) a).character ys) :=
  quotient_character p P q _ (native_history p a)

theorem native_iterated_character {i : Index} (g : Iterates p i) :
    Infinitesimal (actionDiff (atCover p) g.smooth) (definingCenter (atCover p) a).incl
      ((definingCenter (atCover p) a).character ys) :=
  iterated_character p _ (native_history p a) g

end BMSZ.Theory.Paper.Howe
