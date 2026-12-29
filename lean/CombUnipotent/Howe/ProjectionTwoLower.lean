import CombUnipotent.Howe.ProjectionKernelTest

/-!
# A two-row application without a lower cycle assumption

The specified signs give a single generator and supply a nonzero
integral coefficient for every normalization. With the matrix
growth bound and the derived character, this proves equality for
the chosen map as well as the equality of the labels.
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

open BMSZ.AC Theory.GoodOscillator Orbit.MYD _root_.ACResult
variable {x y : ℕ} (p : Paint [x,y]) (P : Choices)
  {Z : Type} {z : centerAt (atCover p) Z}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC (rowSheet p) X}
  {j : X →ₗ[ℂ] (row_rep P p).V}
  (r : RealizesFinite (atCover p) (operators (row_rep P p)) M j)
  (lo : quotientLower p (rowEquations p z))
  (c : (nativeModel (atCover p)).HarishChandra z)
  (t : AlongCenters p c)
  (k : p.kind = .Dstar ∨ (p.kind = .D ∧ p.sign.1 = p.sign.2) ∨
    (p.kind = .M ∧ x ≠ y ∧ AdjacentSigns p))
include r lo t k

theorem two_lower :
    row P p = integralRow p ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (TargetGroup p).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (integralRep p)) p.cycle :=
  two_agree p P k (detects_history p P r lo c t)

variable {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem two_lower_map :
    (project P p D).ker = ⊥ ∧
    D.matrix.form.ker = differences Q.ω (inputAction p (prior P p)) ∧
    ∃ l : Action.Match (row_rep P p) (afterIntegral p D), l.f = project P p D ∧
      ∀ y, l.f (fullClass P p Q y) = D.matrix.form.ker.mkQ y :=
  projection_lower p P r lo c t D (two_points P p D k (detects_history p P r lo c t))

end BMSZ.Theory.Paper.Howe
