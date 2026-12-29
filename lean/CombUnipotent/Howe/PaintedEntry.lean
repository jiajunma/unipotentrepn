import CombUnipotent.Howe.PaintedBlocks

/-! # The specified normalized pair and the determinant at the selected entry -/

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
open RallisRange FamilyBounds

variable {s : Kind} {ys : DualPart} {q : Signs} {A U R S : ClassicalGroup}
  (Z : RallisRange.Rows s ys q A U R) (k : Cases s ys)

/-- Transport the pair itself before evaluating the first integral. -/
def placedPair (e : Z.group k = S) : SchrödingerPair S A := e ▸ Z.pair k

theorem placed_entry (e : Z.group k = S) (d : S.CoverData) :
    Z.problem.family.entry k =
      ⟨S,lines d ys,(placedPair Z k e).dim,(placedPair Z k e).ω,Z.problem.family.γ k⟩ := by
  subst S
  change (ClassicalGroup.Entry.mk (Z.group k) (lines d ys) (Z.pair k).dim
    (Z.doubled k).d.first (Z.problem.family.γ k)) = _
  rw [(Z.doubled k).first]
  rfl

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  (h : 2 ≤ (TargetGroup p).sig.dim)

abbrev rowOscillator := placedPair (rowRows p h) (rowCase p h) (case_group p h)

theorem case_character :
    (rowRows p h).problem.family.γ (rowCase p h) = pre p := by
  apply character_ext
  refine (character_at (rowRows p h).problem.family (rowCase p h)
    (rowRows p h).diagrams.tests).trans ?_
  rw [case_bit]
  cases e : p.before
  · rw [pre_off p e]
    rfl
  rw [(pre_on p e).2]
  rfl

theorem case_entry :
    (rowRows p h).problem.family.entry (rowCase p h) =
      ⟨TargetGroup p,diagramCycles p p.kind,(rowOscillator p h).dim,
        (rowOscillator p h).ω,pre p⟩ := by
  rw [placed_entry _ _ (case_group p h) (cover p.kind p.sign),case_character]
  unfold diagramCycles
  rw [← row_program_orbit p h]

theorem case_formula :
    MYD.formula (TargetGroup p).sig.kind (rowProgram p h).orbit
      ((SourceGroup p).sig.p,(SourceGroup p).sig.q) (rowCase p h).val.1
      (SectionTen.source p.tail.cycle (rowCase p h).val.2) = rawCycle p := by
  rw [case_bit,rawCycle,input_eq]
  change MYD.formula _ _ _ ((TargetGroup p).sig.p,(TargetGroup p).sig.q) _ = _
  rw [row_program_orbit]

end BMSZ.Theory.Paper.Howe
