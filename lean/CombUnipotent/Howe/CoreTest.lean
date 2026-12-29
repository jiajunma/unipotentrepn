import CombUnipotent.Howe.CoreSupport

/-! # Comparison with the ideal test of (2.2), including zero spaces -/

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
variable {ys : DualPart} (p : Paint ys)
  {Y : Action (groupAt p.kind p.sign).G}
  (hw : CasselmanWallach (atCover p) (operators Y))

variable {s : Signature} (e : (groupAt p.kind p.sign).sig = s)
  (a : Adaptation (groupAt p.kind p.sign).space s.dim (family s.kind))

include e

theorem row_kernel_test :
    (family s.kind).kernel s.dim (Neutral.values ys) ⊆
      annihilator ((skewDiff (atCover p) hw).comp a.columnEnvelope.symm.toAlgHom) ↔
      definingKernel p (rowBasis p) ⊆ Annihilator.ideal (skewDiff (atCover p) hw) := by
  subst s
  rw [definingKernel_eq p _ a]
  constructor
  · intro h u hu
    apply Annihilator.mem.mpr
    intro x
    have hv := h (show a.columnEnvelope u ∈ _ from hu) x
    change skewDiff (atCover p) hw (a.columnEnvelope.symm (a.columnEnvelope u)) x = 0 at hv
    rwa [AlgEquiv.symm_apply_apply] at hv
  intro h u hu x
  apply Annihilator.mem.mp (h (show a.columnEnvelope.symm u ∈ definingKernel p a from ?_)) x
  change a.columnEnvelope (a.columnEnvelope.symm u) ∈
    (signatureFamily p).kernel (signatureSize p) (Neutral.values ys)
  rwa [AlgEquiv.apply_symm_apply]

theorem row_killed_test :
    Killed (Neutral.values ys) ((skewDiff (atCover p) hw).comp a.columnEnvelope.symm.toAlgHom) ↔
      rowIdeal p ≤ Annihilator.ideal (skewDiff (atCover p) hw) := by
  subst s
  rw [rowIdeal,greatestIdeal_eq p _ a]
  have hg := greatestMatrix_spec p
  constructor
  · rintro ⟨I,hI,h⟩
    have le := hI.2 hg.1 (hg.2 hI.1)
    intro u hu
    apply Annihilator.mem.mpr
    intro x
    have hv := h (a.columnEnvelope u) (le ((TwoSidedIdeal.mem_comap _).mp hu)) x
    change skewDiff (atCover p) hw (a.columnEnvelope.symm (a.columnEnvelope u)) x = 0 at hv
    rwa [AlgEquiv.symm_apply_apply] at hv
  intro h
  refine ⟨greatestMatrix p,⟨hg.1,fun _ hI _ ↦ hg.2 hI⟩,?_⟩
  intro u hu x
  have hk : a.columnEnvelope.symm u ∈ greatestIdeal p a := by
    rw [greatestIdeal,TwoSidedIdeal.mem_comap,AlgEquiv.apply_symm_apply]
    exact hu
  exact Annihilator.mem.mp (h hk) x

omit e
variable {b : BasisAt (paintedSig p)} (hb : Adapted b)

theorem paper_kernel_test :
    paintedKernel p ⊆ annihilator (classicalDerived hb (X := Y) hw.toSmoothModerate) ↔
      definingKernel p (rowBasis p) ⊆ Annihilator.ideal (skewDiff (atCover p) hw) := by
  rw [← paper_derived hb hw]
  exact row_kernel_test p hw (standardGroup_sig _) (columnBasis hb)

theorem paper_killed_test :
    Killed (Neutral.values ys) (classicalDerived hb (X := Y) hw.toSmoothModerate) ↔
      rowIdeal p ≤ Annihilator.ideal (skewDiff (atCover p) hw) := by
  rw [← paper_derived hb hw]
  exact row_killed_test p hw (standardGroup_sig _) (columnBasis hb)

end BMSZ.Theory.Paper.Howe
