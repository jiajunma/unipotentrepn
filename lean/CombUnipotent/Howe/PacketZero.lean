import CombUnipotent.Howe.PacketAction
import CombUnipotent.Howe.ProjectionFirstCycle

/-! # Unconditional special membership when the predicted orbit is zero -/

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

open Module MvPolynomial

theorem origin_dimension {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {Z : Set (Module.Dual ℂ E)} (h : ∀ z ∈ Z, z = 0) : AV.DualSpace.dim Z = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply AV.DualSpace.dim_le.mpr
  intro n a ha
  by_contra! e
  let i : Fin n := ⟨0,e⟩
  apply X_ne_zero (R := ℂ) i
  apply ha
  intro z hz
  simp [h z hz]

variable (hc : HasColumns (0 : Module.End ℂ (TargetGroup p).V) (SquareRoot.orbit p))
include hc

theorem zero_trace_dimension : traceDimension p (stratum p) = 0 := by
  apply origin_dimension
  rintro _ ⟨T,hT,rfl⟩
  have he := (hT.2 1).trans (hc 1).symm
  rw [powerRank,pow_one,powerRank,pow_one,LinearMap.range_zero,finrank_bot] at he
  have ht := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  subst T
  ext a
  simp [tracePoint]

theorem zero_dimension :
    traceDimension p (stratum p) ≤ AV.DualSpace.dim (rowVariety p (rowIdeal p)) := by
  rw [zero_trace_dimension p hc]
  exact Nat.zero_le _

theorem zero_special (P : Choices) :
    SpecialClassical (paintedSig p) (x :: xs) (row_rep P p) ∧
    Unitarizable (row_rep P p) ∧ HasOrder (atCover p) (row_rep P p) (order p) ∧
    row P p = integralRow p ∧ (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨s,u,_,t,e,v⟩ := zero_row p hc P
  exact ⟨full_special p P (zero_dimension p hc) s,u,t,e,v⟩

omit hc in
theorem linear_first_special (q : Paint [x]) (k : q.kind ≠ .M) (P : Choices) :
    SpecialClassical (paintedSig q) [x] (row_rep P q) ∧
    Unitarizable (row_rep P q) ∧ HasOrder (atCover q) (row_rep P q) (order q) ∧
    row P q = integralRow q ∧ (paintCycles q).has (operators (row_rep P q)) q.cycle := by
  apply zero_special q _ P
  apply zero_source_columns
  rw [source_size]
  cases e : q.kind <;> first | rfl | exact (k e).elim

end BMSZ.Theory.Paper.Howe
