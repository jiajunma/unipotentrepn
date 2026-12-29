import CombUnipotent.Howe.IterateRelation

/-!
# Transport at the source of a successive integral lift
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {xs : DualPart} {x : ℕ} {p : Paint xs} {i j : Index}

theorem nontrivial_match {G : Type} [Group G] {U V : Action G} (e : Action.Match U V) :
    Nontrivial U.V ↔ Nontrivial V.V :=
  ⟨fun _ ↦ e.top.injective.nontrivial,fun _ ↦ e.onto.nontrivial⟩

theorem simple_match {G : Type} [Group G] {U V : Action G} (e : Action.Match U V) :
    U.Simple ↔ V.Simple :=
  ⟨TypeAPacket.matched_simple e,TypeAPacket.matched_simple (TypeAPacket.inverse e)⟩

variable (q : Paint (x :: xs))

theorem source_nonzero : Nontrivial (sourceAt q j).V ↔ Nontrivial (repAt q.tail j).V := by
  rw [sourceAt,← q.dual]

theorem source_simple : (sourceAt q j).Simple ↔ (repAt q.tail j).Simple := by
  rw [sourceAt,← q.dual]

theorem source_unitary : Unitarizable (sourceAt q j) ↔ Unitarizable (repAt q.tail j) := by
  rw [sourceAt,← q.dual]

theorem source_order :
    HasOrder (cover q.kind.dual q.tail.sign) (sourceAt q j) (order q.tail) ↔
    HasOrder (cover q.tail.kind q.tail.sign) (repAt q.tail j) (order q.tail) := by
  rw [sourceAt,← q.dual]

theorem source_quotient (P : Choices) :
    (prior P q).Quotient (sourceAt q j) ↔ (row_rep P q.tail).Quotient (repAt q.tail j) := by
  rw [sourceAt,prior,← q.dual]
  rfl

variable {Q : SchrödingerPair (TargetGroup q) (SourceGroup q)}
  {m : Measure (SourceGroup q).G} [m.IsHaarMeasure] (D : StepData q Q (sourceAt q j) m)

def chosenStep :
    Action.Match (afterIntegral q D) (repAt q (resultAt q (afterIntegral q D))) :=
  chosen standard (step_smooth q D)

theorem chosenStep_order
    (a : HasOrder (cover q.tail.kind q.tail.sign) (repAt q.tail j) (order q.tail)) :
    HasOrder (cover q.kind q.sign) (repAt q (resultAt q (afterIntegral q D))) (order q) :=
  (order_match (chosenStep q D)).mp (step_order q D ((source_order q).mpr a))

end BMSZ.Howe.SmoothTower
