import CombUnipotent.Howe.ProjectionCentral
import CombUnipotent.Howe.ProjectionSmallHistory

/-!
# A terminal test on the iterated integral action

An entire iterated integral history is a quotient of the full row.
One geometric test on its final action and detection on the full row
suffice to compare them, without making a simplicity assumption on
the intermediate full lifts.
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

open Orbit.MYD _root_.ACResult

variable {ys : DualPart} (p : Paint ys) (P : Choices)
  {i : Index} (a : Iterates p i) (h : Meets p (operators (repAt p i)))

include a h

theorem terminal_cycles :
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (repAt p i)) p.cycle ∧
    (repAt p i).Simple := by
  have hi := (iterates_points p a).mp h
  obtain ⟨v,hv,le⟩ := full_upper P p
  obtain ⟨f,hf,hs,ho⟩ := a.quotient P
  have he := cycle_order (X := row_rep P p) (Y := repAt p i) (q := f) hf ho hs hv hi
  exact ⟨(le_antisymm le he) ▸ hv,hi,a.simple_iff.mpr (Associated.nonzero hi (Homogeneous.paint_ne p))⟩

theorem terminal_projection
    (f : (row_rep P p).V →L[ℂ] (repAt p i).V)
    (hf : (row_rep P p).Intertwines (repAt p i) f) (ho : IsOpenMap f) (hs : Function.Surjective f)
    (hd : Visible (X := row_rep P p) (paintCycles p)
      (kernel (t := operators (row_rep P p)) (r := operators (repAt p i)) (q := f) hf)) :
    ∃ l : Action.Match (row_rep P p) (repAt p i), l.f = f := by
  obtain ⟨hv,hi,_⟩ := terminal_cycles p P a h
  exact projection_iso (row_smooth P p).chains.1 hf ho hs hv hi hd le_rfl

theorem terminal_agreement
    (hd : ∀ M, Visible (X := row_rep P p) (paintCycles p) M) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨f,hf,hs,ho⟩ := a.quotient P
  obtain ⟨l,_⟩ := terminal_projection p P a h f hf ho hs (hd _)
  obtain ⟨hv,_,s⟩ := terminal_cycles p P a h
  exact ⟨(a.agrees_iff P).mpr ⟨l⟩,(simple_match l).mpr s,unitary_pull l a.unitary,
    row_genuine P p,HasOrder.pull l a.bound,hv⟩

theorem terminal_character {Z : Type} (z : Center (groupAt p.kind p.sign).sig Z (rowAlgebra p))
    (I : Set (rowAlgebra p))
    (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
    (hz : Infinitesimal (rowDiff P p) z.incl (z.character ys)) :
    annihilator (rowDiff P p) = I ∧
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧ row P p = i := by
  obtain ⟨r,s,u,g,b,c⟩ := terminal_agreement p P a h (central_visible p z I P pr hz)
  exact ⟨(central_simple p z I P pr hz s).1,s,u,g,b,c,r⟩

end BMSZ.Theory.Paper.Howe
