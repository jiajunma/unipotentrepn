import CombUnipotent.Howe.CoreDerived

/-! # Equality of the annihilators on compact-finite and smooth vectors -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] {M : HC (rowSheet p) E}
  {j : E →ₗ[ℂ] Y.V} (r : RealizesFinite (atCover p) (operators Y) M j)

include r

theorem skewDiff_finite (u : matrixEnvelope p) (x : E) :
    j (M.fibre.d u x) = skewDiff (atCover p) hw u (j x) := by
  have := hw.poly
  have := Moment.separating (X := Y.V)
  obtain ⟨u,rfl⟩ := matrix_onto (atCover p) u
  rw [skewDiff_real]
  exact compare_envelope (atCover p) r hw.toSmoothModerate.weakAction
    (ContinuousLinearMap.id ℂ Y.V) (fun _ _ ↦ rfl) (row_sheet p) (fun _ ↦ rfl)
    (row_matrix p) u x

theorem skewDiff_ann :
    Annihilator.ideal (skewDiff (atCover p) hw) = M.fibre.ann := by
  have := hw.poly
  have := hw.count
  have e := (skewDiff_derived (atCover p) hw).smooth (dk := (groupAt p.kind p.sign).dk)
    (i := (groupAt p.kind p.sign).native.K.subtype) hw.complete
    (fun y ↦ (hw.strong y).comp continuous_subtypeVal.inv)
    (groupAt p.kind p.sign).native.separates
  ext u
  constructor
  · intro hu
    apply Annihilator.mem.mpr
    intro x
    apply r.injective
    exact (skewDiff_finite p hw r u x).trans ((Annihilator.mem.mp hu (j x)).trans (map_zero j).symm)
  intro hu
  apply Annihilator.mem.mpr
  change u ∈ annihilator (skewDiff (atCover p) hw)
  rw [← e]
  intro y hy
  change y ∈ FinitePart (groupAt p.kind p.sign) (operators Y) at hy
  rw [← r.image] at hy
  obtain ⟨x,rfl⟩ := hy
  exact (skewDiff_finite p hw r u x).symm.trans
    ((congrArg j (Annihilator.mem.mp hu x)).trans (map_zero j))

end BMSZ.Theory.Paper.Howe
