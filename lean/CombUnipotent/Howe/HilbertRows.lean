import CombUnipotent.Howe.HilbertFull
import CombUnipotent.Howe.PrescribedRows
import CombUnipotent.Howe.CompactJetRows

/-!
# Recovery before a nonvanishing test

Use every painted label, including the empty one. The two assertions
apply to the full iteration and the auxiliary integral iteration
independently of any comparison between them.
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

variable {xs : DualPart} (P : Choices)

theorem row_recovery (p : Paint xs) :
    let T := groupAt p.kind p.sign
    let d := cover p.kind p.sign
    let h := row_smooth P p
    Nonempty (Completion (S := groupAt p.kind p.sign) (row_rep P p)) ∧
    ∀ (c : Completion (S := groupAt p.kind p.sign) (row_rep P p)) (A : CartanAxes T.space T.sig),
      letI := c.normed
      letI := c.ip
      letI := c.complete
      locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      ∃ v : h.smoothDual.V →L⋆[ℂ] c.H, (∀ x y, h.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
        Function.Injective v ∧ DenseRange v ∧
        locus (inverseAdjoint c.act) (axes d A) = Set.range v ∧
        locus (inverseAdjoint c.act) allLines = Set.range v :=
  recovery (row_smooth P p)

theorem integral_recovery (p : Paint xs) :
    let T := groupAt p.kind p.sign
    let d := cover p.kind p.sign
    let h := (integral_iterates p).smooth
    Nonempty (Completion (S := groupAt p.kind p.sign) (integralRep p)) ∧
    ∀ (c : Completion (S := groupAt p.kind p.sign) (integralRep p)) (A : CartanAxes T.space T.sig),
      letI := c.normed
      letI := c.ip
      letI := c.complete
      locus c.act (axes d A) = Set.range c.j ∧ locus c.act allLines = Set.range c.j ∧
      ∃ v : h.smoothDual.V →L⋆[ℂ] c.H, (∀ x y, h.dualEvaluation x y = ⟪v y,c.j x⟫_ℂ) ∧
        Function.Injective v ∧ DenseRange v ∧
        locus (inverseAdjoint c.act) (axes d A) = Set.range v ∧
        locus (inverseAdjoint c.act) allLines = Set.range v :=
  recovery (integral_iterates p).smooth

end BMSZ.Howe.SmoothTower
