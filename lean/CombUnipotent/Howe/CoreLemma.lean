import CombUnipotent.Howe.CoreTest

/-! # JAMS Lemma 10.8 under the one ideal dimension estimate -/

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
variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Y : Action (groupAt p.kind p.sign).G}
  (hw : CasselmanWallach (atCover p) (operators Y))

variable {v : MarkedCycle} (h : (paintCycles p).has (operators Y) v)
  {b : BasisAt (paintedSig p)} (hb : Adapted b)
  (lo : traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)))

include h lo

theorem bounded_power
    (hc : paintedKernel p ⊆ annihilator (classicalDerived hb (X := Y) hw.toSmoothModerate)) :
    ∃ n, MixedBound.Power (rowIdeal p) n (Annihilator.ideal (skewDiff (atCover p) hw)) :=
  skewDiff_power p hw h (rowBasis p) ((paper_kernel_test p hw hb).mp hc) lo

theorem bounded_top [Nontrivial Y.V]
    (hc : paintedKernel p ⊆ annihilator (classicalDerived hb (X := Y) hw.toSmoothModerate)) :
    AV.DualSpace.dim (rowVariety p (Annihilator.ideal (skewDiff (atCover p) hw))) =
      traceDimension p (stratum p) ∧ v ≠ 0 := by
  have hk := (paper_kernel_test p hw hb).mp hc
  exact ⟨le_antisymm (skewDiff_upper p hw h)
    ((rowIdeal_lower p (rowBasis p)).mpr lo _ (Annihilator.proper _) hk),
    skewDiff_nonzero p hw h _ hk lo⟩

theorem lemma_10_8_of_kernel (hi : Y.Simple)
    (hc : paintedKernel p ⊆ annihilator (classicalDerived hb (X := Y) hw.toSmoothModerate)) :
    Killed (Neutral.values (x :: xs)) (classicalDerived hb (X := Y) hw.toSmoothModerate) ∧
      v ≠ 0 := by
  obtain ⟨hm,hv⟩ := skewDiff_simple p hw h (rowBasis p) ((paper_kernel_test p hw hb).mp hc) lo hi
  exact ⟨(paper_killed_test p hw hb).mpr hm,hv⟩

/-- On the given smooth representation the character is evaluated on the
entire invariant center. The single dimension inequality is the input of
issue 386. The representation need only be simple for the real group. -/
theorem lemma_10_8_of_dimension (hi : Y.Simple)
    (hc : ∀ z : paintedInvariants p, classicalDerived hb (X := Y) hw.toSmoothModerate z.val =
      algebraMap ℂ _ (paintedCharacter p (fixedElement z))) :
    Killed (Neutral.values (x :: xs)) (classicalDerived hb (X := Y) hw.toSmoothModerate) ∧
      v ≠ 0 :=
  lemma_10_8_of_kernel p hw h hb lo hi (paper_kernel_of p hb hw hc)

end BMSZ.Theory.Paper.Howe
