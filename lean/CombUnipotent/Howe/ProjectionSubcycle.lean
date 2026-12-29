import CombUnipotent.Howe.ProjectionDescent
import CombUnipotent.Analysis.IntegralCycleReflectionTransport

/-!
# Propagation of an upper estimate through a painted row

The difference from the predicted input is effective, multiplicity
free and in the same fibre. Applying the diagram formula keeps it
multiplicity free. Its coefficients are therefore zero or one, even
if the missing part of the input disappears entirely.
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

open Orbit.MYD _root_.ACResult Module

theorem free_nonneg {v : MarkedCycle} (h : MultiplicityFree v) : 0 ≤ v := by
  intro i
  by_cases hi : i ∈ v.support
  · rw [h.one i hi]
    exact zero_le_one
  rw [Finsupp.notMem_support_iff.mp hi]
  exact le_rfl

theorem subcycle_formula {v w : MarkedCycle} {s b : Kind} {xs : DualPart} {q : Signs}
    (hm : MultiplicityFree v) (hf : v ∈ fibreSpan s xs q)
    (hw : 0 ≤ w) (hle : w ≤ v) (ys : DualPart) (t : Signs) :
    MYD.formula b ys q t w ≤ MYD.formula b ys q t v := by
  have hu : v - w ≤ v := sub_le_self _ hw
  have hc := hm.of_le hu (sub_nonneg.mpr hle)
  have hd := subcycle_mem hf (sub_nonneg.mpr hle) hu
  rw [← sub_nonneg,← map_sub]
  exact free_nonneg (hc.formula hd _ _ _)

theorem input_strict (e : Bool) : StrictMono (inputMap e) := by
  intro a b h
  rw [← sub_pos,← map_sub]
  apply map_positive _ (sub_pos.mpr h)
  rintro ⟨_,E,rfl⟩ _
  change 0 < inputMap e (generator E)
  cases e
  · exact generator_pos E
  · change 0 < linearTwist (-1) (-1) (generator E)
    rw [twist_generator]
    exact generator_pos _

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))

def rawLift : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  MYD.formula (TargetGroup p).sig.kind (SquareRoot.orbit p)
    ((SourceGroup p).sig.p,(SourceGroup p).sig.q)
    ((TargetGroup p).sig.p,(TargetGroup p).sig.q)

theorem raw_dominance (h : 2 ≤ (TargetGroup p).sig.dim)
    {w : MarkedCycle} (hw : 0 ≤ w) (hle : w ≤ inputMap p.before p.tail.cycle) :
    rawLift p w ≤ rawCycle p := by
  let B := rowProgram p h
  have ht := p.twists (diagram_realizes p rfl) (diagram_realizes p.tail p.dual) h
  have he : inputMap p.before p.tail.cycle =
      SectionTen.source (diagramStage p.tail p.dual).cycle B.before := by
    rw [input_eq]
    exact congrArg (SectionTen.source p.tail.cycle) ht.1.symm
  have m := (paint_free (diagram_realizes p.tail p.dual)).source B.before
  have f := (test_data B.setup.part B.setup.star_even B.member B.in_tests).2.2
  rw [rawCycle, he]
  rw [he] at hle
  exact subcycle_formula m f hw hle _ _

end BMSZ.Theory.Paper.Howe
