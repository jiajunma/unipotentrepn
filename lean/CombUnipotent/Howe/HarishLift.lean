import CombUnipotent.Howe.HarishAt

/-! # The invariant kernel on full lifts and their quotients -/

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

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys) (P : Choices)
  {b : BasisAt (paintedSig p)} (hb : Adapted b)

theorem native_paper_character (z : paintedInvariants p) :
    classicalDerived hb (X := row_rep P p) (row_smooth P p).toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z)) :=
  paper_character_of p hb (row_smooth P p) (native_character p P) z

theorem native_paper_kernel :
    paintedKernel p ⊆ annihilator
      (classicalDerived hb (X := row_rep P p) (row_smooth P p).toSmoothModerate) :=
  paper_kernel_of p hb (row_smooth P p) (native_paper_character p P hb)

variable {Y : Action (groupAt p.kind p.sign).G} (q : (row_rep P p).Quotient Y)

theorem native_quotient_paper (z : paintedInvariants p) :
    classicalDerived hb (X := Y) (quotient_smooth p P q).toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z)) :=
  paper_character_of p hb (quotient_smooth p P q) (fun a ↦ native_quotient_character p P a q) z

theorem native_quotient_kernel :
    paintedKernel p ⊆ annihilator
      (classicalDerived hb (X := Y) (quotient_smooth p P q).toSmoothModerate) :=
  paper_kernel_of p hb (quotient_smooth p P q) (native_quotient_paper p P hb q)

variable {i : Index} (g : Iterates p i)

theorem native_iterated_paper (z : paintedInvariants p) :
    classicalDerived hb (X := repAt p i) g.smooth.toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z)) :=
  paper_character_of p hb g.smooth (fun a ↦ native_iterated_character p a g) z

theorem native_iterated_kernel :
    paintedKernel p ⊆ annihilator (classicalDerived hb (X := repAt p i) g.smooth.toSmoothModerate) :=
  paper_kernel_of p hb g.smooth (native_iterated_paper p hb g)

end BMSZ.Theory.Paper.Howe
