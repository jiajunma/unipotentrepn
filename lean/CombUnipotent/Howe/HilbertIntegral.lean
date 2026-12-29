import CombUnipotent.Howe.HilbertRows

/-!
# The actual right quotient of a convergent matrix integral

The inverse adjoint recovers the right quotient with the reduced
matrix pairing. The same assertion holds after both twists at a step.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open CompactJet Analysis.Polar.Lie HilbertOrbit

theorem IntegralModel.right_recovery {S A : ClassicalGroup} {Q : SchrödingerPair S A}
    {X : Theory.Action A.G} {m : Measure A.G} [m.IsHaarMeasure] (D : IntegralModel Q X m)
    (c : Completion (S := S) D.left) (B : CartanAxes S.space S.sig) :
    let J : Pairing D.left.V D.right.V := Pairing.reduce D.matrix.form
    ∃! v : D.right.V →L⋆[ℂ] c.H, (∀ x y, J x y = ⟪v y,c.j x⟫_ℂ) ∧
      Function.Injective v ∧ DenseRange v ∧
      (∀ g y, inverseAdjoint c.act g (v y) = v (operators D.right g y)) ∧
      locus c.act (axes Q.target B) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      locus (inverseAdjoint c.act) (axes Q.target B) = Set.range v ∧
      locus (inverseAdjoint c.act) allLines = Set.range v :=
  c.pair D.pairing B

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Theory.Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]

theorem step_right_recovery (D : StepData p Q X m)
    (c : Completion (S := TargetGroup p) (afterIntegral p D))
    (B : CartanAxes (TargetGroup p).space (TargetGroup p).sig) :
    let J : Pairing (afterIntegral p D).V (rightStep p D).V := Pairing.reduce D.matrix.form
    ∃! v : (rightStep p D).V →L⋆[ℂ] c.H, (∀ x y, J x y = ⟪v y,c.j x⟫_ℂ) ∧
      Function.Injective v ∧ DenseRange v ∧
      (∀ g y, inverseAdjoint c.act g (v y) = v (operators (rightStep p D) g y)) ∧
      locus c.act (axes (cover p.kind p.sign) B) = Set.range c.j ∧
      locus c.act allLines = Set.range c.j ∧
      locus (inverseAdjoint c.act) (axes (cover p.kind p.sign) B) = Set.range v ∧
      locus (inverseAdjoint c.act) allLines = Set.range v :=
  c.pair (step_dual p D) B

end BMSZ.Howe.SmoothTower
