import CombUnipotent.Howe.InducedReading
import CombUnipotent.Howe.SobolevStage

/-!
# Applying the rank calculation to a contragredient pair

Keep the original two topological vector spaces and the actual
pairing whose matrix coefficients satisfy the growth estimate.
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
open RallisRange FamilyBounds
open Theory.GoodIntegral Analysis.StarExact.IntegralTests

variable {s : Kind} {ys : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : RallisRange.Rows s ys q A U R)
  {d : A.CoverData} {X Y : Action A.G} {J : Pairing X.V Y.V}
  (b : Contragredient d (operators X) (operators Y) J)
  {w : MarkedCycle}

/-- Use the uniformity of the given additive group for both source actions. -/
def actionRanks (b : Contragredient d (operators X) (operators Y) J) (w : MarkedCycle) : Prop :=
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  letI := b.left.poly
  letI := b.left.count
  letI := b.left.complete
  letI := b.right.poly
  letI := b.right.count
  letI := b.right.complete
  ChartRanks Z.normalizedProblem (operators X) (operators Y) w

def actionEstimate (b : Contragredient d (operators X) (operators Y) J) (w : MarkedCycle) : Prop :=
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  letI := b.left.poly
  letI := b.left.count
  letI := b.left.complete
  letI := b.right.poly
  letI := b.right.count
  letI := b.right.complete
  SectionEstimate Z.normalizedProblem (operators X) (operators Y) w

def actionInduction (b : Contragredient d (operators X) (operators Y) J) : Prop :=
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  letI := b.left.poly
  letI := b.left.count
  letI := b.left.complete
  letI := b.right.poly
  letI := b.right.count
  letI := b.right.complete
  Z.RealInduction (operators X) (operators Y)

variable {μ : ℝ}
  (hg : Genuine A.native.defining (operators X))
  (hu : Unitarizable X)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J)
  (hμ : -(kappa s ys.sum (q.1+q.2) : ℝ) - 1 < μ)
  (hw : w ∈ fibreSpan s.dual (DualPart.momentDescent ys (q.1+q.2)) q)
  (ha : onOrbit d (DualPart.momentDescent ys (q.1+q.2)) (operators X) w)

include hg hu hb hμ hw ha in
theorem action_ranks_of_real (t : actionInduction Z b) : actionRanks Z b w := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := b.left.poly
  have := b.left.count
  have := b.left.complete
  have := b.right.poly
  have := b.right.count
  have := b.right.complete
  obtain ⟨r⟩ := BMSZ.Howe.Sobolev.action_pair b hg hu
  exact Z.ranks_of_real r hb hμ hw ⟨b.left.admits,ha⟩ t

theorem action_estimate_of_ranks (t : actionRanks Z b w) : actionEstimate Z b w := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := b.left.poly
  have := b.left.count
  have := b.left.complete
  have := b.right.poly
  have := b.right.count
  have := b.right.complete
  exact estimate_of_ranks Z.normalizedProblem (π := operators X) (σ := operators Y) t

include hg hu hb hμ ha in
theorem action_reading (t : actionEstimate Z b w) (k : Cases s ys) :
    letI := b.left.poly
    letI := b.left.count
    let c := MYD.formula s ys q k.val.1 (SectionTen.source w k.val.2)
    (Z.problem.family.entry k).Realized (operators X) J ⟨c,c,c⟩ := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := b.left.poly
  have := b.left.count
  have := b.left.complete
  have := b.right.poly
  have := b.right.count
  have := b.right.complete
  obtain ⟨r⟩ := BMSZ.Howe.Sobolev.action_pair b hg hu
  exact Z.entry_of_estimate r hb hμ ⟨b.left.admits,ha⟩ t k

end BMSZ.Theory.Paper.Howe
