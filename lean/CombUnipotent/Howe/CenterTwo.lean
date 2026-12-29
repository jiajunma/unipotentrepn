import CombUnipotent.Howe.CenterBound
import CombUnipotent.Howe.PolarNoncompact

/-!
# Height two with the prescribed phases on the real pair

In type D* no extra signature or sign condition is required at
height two. Include the balanced orthogonal case and the indicated
metaplectic signs with unequal row sizes. Each case supplies
nonvanishing and the singleton bound independently of the
infinitesimal character or annihilator comparison.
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

open Orbit.MYD _root_.ACResult GoodOscillator

variable {x y : ℕ} (p : Paint [x,y]) (P : Choices)
  (k : p.kind = .Dstar ∨ (p.kind = .D ∧ p.sign.1 = p.sign.2) ∨
    (p.kind = .M ∧ x ≠ y ∧ AdjacentSigns p))
include k

theorem two_occupied :
    (∃ E, p.cycle = MYD.generator E) ∧ Nontrivial (integralRep p).V := by
  refine ⟨two_generator p ?_,aligned_integral_nonzero standard p ?_⟩
  · rcases k with e|⟨e,_⟩|⟨_,h,_⟩
    · simp [e]
    · simp [e]
    · exact fun _ ↦ h
  rcases k with e|⟨e,a⟩|⟨e,_,a⟩
  · exact aligned_two_dstar standard p e
  · exact aligned_two_d standard p e a
  · exact (aligned_two_m standard p e).mpr a

theorem two_agree
    (d : ∀ M, Visible (X := row_rep P p) (paintCycles p) M) :
    row P p = integralRow p ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (integralRep p)) p.cycle :=
  singleton_integral p P (two_occupied p k).1 d (integral_iterates p) (two_occupied p k).2

theorem two_history {Z : Type} {z : centerAt (atCover p) Z}
    (h : (nativeModel (atCover p)).HarishChandra z) (t : AlongCenters p h)
    (I : Set (rowAlgebra p))
    (pr : PolynomialImage.Annihilators (centralStage p z I) (paintedPaths p) (paintedRanks p)) :
    annihilator (rowDiff P p) = I ∧ row P p = integralRow p ∧
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (integralRep p)) p.cycle :=
  history_singleton p P (two_occupied p k).1 h t I pr (integral_iterates p) (two_occupied p k).2

end BMSZ.Theory.Paper.Howe
