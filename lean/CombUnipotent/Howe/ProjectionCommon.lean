import CombUnipotent.Howe.ProjectionTwoLower

/-!
# One top point common to every good filtration

Use the same realization and the very same invariant character
as in the kernel test. The point in the graded support obtained
from the PBW estimate belongs to every good filtration of this action.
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

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

open Theory.GoodOscillator

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {σ : (TargetGroup p).G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}
  {M : HC (rowSheet p) X} {Z : Type} (z : centerAt (atCover p) Z)
  (r : RealizesFinite (atCover p) σ M j) (a : CasselmanWallach (atCover p) σ)
  {δ : rowAlgebra p →ₐ[ℂ] Module.End ℂ E}
  (hd : Compatible (directions (atCover p)) σ δ)
  (hz : Infinitesimal δ z.incl (z.character (x :: xs)))

include r a hd hz

theorem common_point [Nontrivial E] (lo : quotientLower p (rowEquations p z))
    {v : MarkedCycle} (h : (paintCycles p).has σ v) :
    ∃ y ∈ (TargetGroup p).space.p, HasColumns y (SquareRoot.orbit p) ∧
    ∀ F : Layers (TargetGroup p).V E,
      Layers.Good (paintedPaths p) (TargetGroup p).native.K.subtype σ F →
      y ∈ gradedSet p F := by
  have := h.1.2.1.dual
  have hx : Nontrivial X := finite_nontrivial p r h
  have : Nontrivial M.fibre.V := hx
  obtain ⟨F,g,d⟩ := compact_dimension p r (finite_of_realization r a)
  have lower := lo _ (Annihilator.proper M.fibre.d) (row_equations p z r a hd hz)
  obtain ⟨y,hy,hp,hc⟩ := dimension_point p F h g (lower.trans d)
  exact ⟨y,hp,hc,fun _ f ↦ Weak.support_le g f hy⟩

end BMSZ.Theory.Paper.Howe
