import CombUnipotent.Howe.CenterActions

/-!
# Central transfer for the full smooth row with both signs

Differentiate the actual quotient action before its output twist.
The source character is pulled back along the given input action.
The same quotient and the selected representative of the next
row are compared by the smooth tower isomorphism.
-/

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

open GoodOscillator BMSZ.Howe.CenterTransfer

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

abbrev beforeCover := cover p.kind.dual p.tail.sign

theorem row_delete : Neutral.Delete (TargetGroup p).sig (SourceGroup p).sig x xs :=
  ((diagram_realizes p rfl).successor (diagram_realizes p.tail p.dual)).delete

variable (P : Choices) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {Z Y : Type} {z : centerAt (atCover p) Z} {y : centerAt (beforeCover p) Y}

theorem full_step_character
    (T : Przebinda z y (targetDiff Q (atCover p)) (sourceDiff Q (beforeCover p)))
    (H : (nativeModel (beforeCover p)).HarishChandra y)
    (c : Infinitesimal (actionDiff (beforeCover p) (tail_smooth P p)) y.incl (y.character xs)) :
    Infinitesimal (rowDiff P p) z.incl (z.character (x :: xs)) := by
  have := (tail_smooth P p).poly
  have := (tail_smooth P p).count
  let X := Q.fullObject (inputAction p (prior P p))
  have a : CasselmanWallach (atCover p) (operators X) :=
    Q.full_casselmanWallach ((tail_smooth P p).twist (pre p))
  let δ := actionDiff (atCover p) a
  have g := action_compatible (atCover p) a
  have b : Infinitesimal δ z.incl (z.character (x :: xs)) :=
    lemma_10_7_twisted (β := pre p) (Ω := Q.ω) (π := operators (prior P p))
      (row_delete p) T H.transpose g (action_compatible (beforeCover p) (tail_smooth P p))
      (target_compatible Q (atCover p)) (source_compatible Q (beforeCover p))
      (diagramStage p.tail p.dual).neg (diagramStage p.tail p.dual).add
      (operation_square _ _ _) c
  have gt : Compatible (directions (atCover p))
      (operators (calculation p Q (prior P p))) δ :=
    g.twist (post p) (operation_square _ _ _) (diagramStage p rfl).add
  let i := comparison P p Q (tail_smooth P p) (tail_label P p)
  exact push_character (atCover p) z (x :: xs) i.intertwines i.onto (row_smooth P p) gt b

theorem spectral_step
    (h : (nativeModel (atCover p)).HarishChandra z)
    (h' : (nativeModel (beforeCover p)).HarishChandra y)
    (test : Tests h h' (targetDiff Q (atCover p)) (sourceDiff Q (beforeCover p)))
    (lift : Lifts z y (targetDiff Q (atCover p)) (sourceDiff Q (beforeCover p)))
    (c : Infinitesimal (actionDiff (beforeCover p) (tail_smooth P p)) y.incl (y.character xs)) :
    Infinitesimal (rowDiff P p) z.incl (z.character (x :: xs)) :=
  full_step_character p P Q (test.transfer (row_delete p).rank lift) h' c

end BMSZ.Theory.Paper.Howe
