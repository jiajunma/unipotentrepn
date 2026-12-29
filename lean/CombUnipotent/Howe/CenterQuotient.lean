import CombUnipotent.Howe.CenterSeries

/-!
# Characters and annihilators on actual quotients of a painted row

Use lift data only along the given history. The quotient can be any
open Hausdorff quotient of its last full action, including the final
integral action. No intermediate simplicity or nonvanishing is used.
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

open GoodOscillator Orbit.MYD _root_.ACResult

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open
variable {ys : DualPart} (p : Paint ys) (P : Choices)
  {Y : Action (groupAt p.kind p.sign).G} (q : (row_rep P p).Quotient Y)
  {Z : Type} {z : centerAt (atCover p) Z}
  (h : (nativeModel (atCover p)).HarishChandra z) (t : AlongCenters p h)

theorem quotient_smooth : (row_rep P p).Quotient Y →
    CasselmanWallach (atCover p) (operators Y) :=
  smooth_quotient (X := row_rep P p) (d := atCover p) (row_smooth P p)

include t

theorem quotient_character :
    Infinitesimal (actionDiff (atCover p) (quotient_smooth p P q)) z.incl (z.character ys) := by
  obtain ⟨f,hf,hs,_⟩ := q
  exact push_character _ z ys hf hs _ (row_compatible P p) (history_character p P h t)

theorem iterated_character {i : Index} (a : Iterates p i) :
    Infinitesimal (actionDiff (atCover p) a.smooth) z.incl (z.character ys) :=
  quotient_character p standard (a.quotient standard) h t

variable (I : Set (rowAlgebra p))
  (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p))
include pr

theorem quotient_primitive (s : Y.Simple) :
    let δ := actionDiff (atCover p) (quotient_smooth p P q)
    algebraicAnn (groupAt p.kind p.sign).native.K.subtype (operators Y) δ = I ∧
    annihilator δ = I ∧
    ∃ v, (paintCycles p).has (operators Y) v ∧ v ≠ 0 ∧ v ≤ p.cycle := by
  have b := quotient_smooth p P q
  have := b.poly
  have := b.count
  obtain ⟨v,hv,le⟩ := quotient_upper P p q
  have c := action_compatible (atCover p) b
  obtain ⟨e,n⟩ := (central_primitive p z I pr).algebraic hv s.1 s.2 c
    (quotient_character p P q h t)
  have eq := c.derived.smooth (i := (groupAt p.kind p.sign).native.K.subtype)
    (dk := (groupAt p.kind p.sign).dk) b.complete
    (fun y ↦ (b.strong y).comp continuous_subtypeVal.inv) (groupAt p.kind p.sign).native.separates
  exact ⟨e,eq.symm.trans e,v,hv,n,le⟩

theorem history_primitive {i : Index} (a : Iterates p i)
    (n : Nontrivial (repAt p i).V) :
    let δ := actionDiff (atCover p) a.smooth
    algebraicAnn (groupAt p.kind p.sign).native.K.subtype (operators (repAt p i)) δ = I ∧
    annihilator δ = I ∧
    ∃ v, (paintCycles p).has (operators (repAt p i)) v ∧ v ≠ 0 ∧ v ≤ p.cycle :=
  quotient_primitive p standard (a.quotient standard) h t I pr (a.simple_iff.mpr n)

end BMSZ.Theory.Paper.Howe
