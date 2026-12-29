import CombUnipotent.Howe.IterateUnique

/-!
# Calculating the canonical integral iteration

The label formula applies to any smooth action representing the
preceding integral row. Each calculation gives a comparison of actual
continuous group actions.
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

variable {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]

theorem integral_prior_mem :
    integralRow p.tail ∈ (tower standard).cw p.kind.dual p.tail.sign := by
  rw [← p.dual]
  exact (integral_iterates p.tail).mem standard

theorem integral_prior_smooth :
    CasselmanWallach (cover p.kind.dual p.tail.sign) (operators (integralPrior p)) :=
  (member standard _ (integral_prior_mem p)).1

theorem integral_prior_label :
    integralRow p.tail = tag p.kind.dual p.tail.sign (label (integralPrior p)) :=
  (member standard _ (integral_prior_mem p)).2.symm

theorem integral_prior_bound :
    HasOrder (cover p.kind.dual p.tail.sign) (integralPrior p) (order p.tail) :=
  (source_order p).mpr (integral_iterates p.tail).bound

theorem integral_data (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
    (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] :
    ∃ D : StepData p Q (integralPrior p) m, 0 < D.c ∧ D.InputBound (order p.tail) :=
  step_exists p Q m (integral_prior_bound p)

theorem integral_step (D : StepData p Q (integralPrior p) m) :
    integralRow p = resultAt p (afterIntegral p D) :=
  (integral_iff p _).mp ((integral_iterates p.tail).extend D)

variable {X : Action (SourceGroup p).G} (D : StepData p Q X m)
  (r : integralRow p.tail = tag p.kind.dual p.tail.sign (label X))

include r

theorem integral_formula :
    integralRow p = resultAt p (afterIntegral p D) := by
  have h := (tag_injective p.kind.dual p.tail.sign)
    ((integral_prior_label p).symm.trans r)
  obtain ⟨a⟩ := (label_iff (integral_prior_smooth p)).mp h
  obtain ⟨F,_,_⟩ := integral_data p Q m
  obtain ⟨e⟩ := integral_step_match p F D a
  exact (integral_step p F).trans (congrArg (tag p.kind p.sign) (label_eq e))

def integral_comparison : Action.Match (afterIntegral p D) (integralRep p) := by
  rw [integralRep,integral_formula p D r]
  exact chosen standard (step_smooth p D)

theorem integral_simple_test :
    (integralRep p).Simple ↔ ∃ x u y v,
      (∫ k, D.J (inputAction p X k x) y * Q.ω.coeff (1,k) u v ∂m) ≠ 0 :=
  (integral_iterates p).simple_iff.trans
    ((nontrivial_match (integral_comparison p D r)).symm.trans D.nonzero_iff)

end BMSZ.Howe.SmoothTower
