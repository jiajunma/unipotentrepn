import CombUnipotent.Howe.EvenLine
import CombUnipotent.Howe.CoreLifts
import CombUnipotent.Howe.WeylActual

/-! # The oscillator kernel on the full smooth quotient with both row twists -/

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

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

open BMSZ.Howe (schrodingerTarget schrodingerCCR targetWeyl_maximal joint_constancy)
open ClassicalSpace ClassicalSpace.PolarOrbit
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (P : Choices)
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))

theorem oscillator_zero (v : algebraAt (atCover p)) (hv : targetDiff Q (atCover p) v = 0)
    (y : (row_rep P p).V) :
    actionDiff (atCover p) (row_smooth P p) v y = 0 := by
  have := (tail_smooth P p).poly
  have := (tail_smooth P p).count
  let X := Q.fullObject (inputAction p (prior P p))
  have a : CasselmanWallach (atCover p) (operators X) :=
    Q.full_casselmanWallach ((tail_smooth P p).twist (pre p))
  let δ := actionDiff (atCover p) a
  have g := action_compatible (atCover p) a
  have ht := (action_compatible (beforeCover p) (tail_smooth P p)).twist (pre p)
    (operation_square _ _ _) (diagramStage p.tail p.dual).add
  have gt : Compatible (directions (atCover p))
      (operators (calculation p Q (prior P p))) δ :=
    g.twist (post p) (operation_square _ _ _) (diagramStage p rfl).add
  let i := comparison P p Q (tail_smooth P p) (tail_label P p)
  obtain ⟨w,rfl⟩ := i.onto y
  have hb : CasselmanWallach (atCover p) (operators (row_rep P p)) := row_smooth P p
  have := hb.poly
  have := Moment.separating (X := (row_rep P p).V)
  refine (gt.intertwine (action_compatible (atCover p) hb) i.f i.intertwines v w).symm.trans ?_
  have hz : δ v w = (0 : ℂ) • w :=
    scalar_full (Ω := Q.ω) (π := (pre p).twist (operators (prior P p))) g ht
      (target_compatible Q (atCover p)) (source_compatible Q (beforeCover p))
      (nativeModel (beforeCover p)).antipode (diagramStage p.tail p.dual).neg v 0
      (by rw [hv,map_zero,map_zero]) 0 (fun _ ↦ by simp) w
  exact (congrArg i.f (hz.trans (zero_smul ℂ w))).trans (map_zero i.f)

theorem oscillator_kernel :
    TwoSidedIdeal.ker (schrodingerTarget Q) ≤
      Annihilator.ideal (skewDiff (atCover p) (row_smooth P p)) := by
  intro u hu
  obtain ⟨v,rfl⟩ := matrix_onto (atCover p) u
  have hv : targetDiff Q (atCover p) v = 0 := by
    rw [target_is_weyl,AlgHom.comp_apply]
    exact (TwoSidedIdeal.mem_ker _).mp hu
  apply Annihilator.mem.mpr
  intro y
  exact (LinearMap.congr_fun (skewDiff_real (atCover p) (row_smooth P p) v) y).trans
    (oscillator_zero p P Q v hv y)

end BMSZ.Theory.Paper.Howe
