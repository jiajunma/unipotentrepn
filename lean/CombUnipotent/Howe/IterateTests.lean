import CombUnipotent.Howe.IterateFormula

/-!
# A criterion on integrals for a full simple row

The first test asks for one nonzero integral. The second tests every
completed tensor outside the closed span of differences. The two
tests can be imposed on any one choice of the integral data.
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

def IntegralTests (D : StepData p Q (integralPrior p) m) : Prop :=
  (∃ x u y v, (∫ k, D.J (inputAction p (integralPrior p) k x) y *
    Q.ω.coeff (1,k) u v ∂m) ≠ 0) ∧
  ∀ z ∉ differences Q.ω (inputAction p (integralPrior p)), ∃ w f,
    D.matrix.form z (pureTensor w f) ≠ 0

theorem integral_tests_iff (D : StepData p Q (integralPrior p) m) :
    IntegralTests p D ↔ Nontrivial (afterIntegral p D).V ∧ Function.Injective D.projection :=
  and_congr D.nonzero_iff.symm D.detects_iff.symm

theorem integral_tests_full (P : Choices) (r : row P p.tail = integralRow p.tail)
    (D : StepData p Q (integralPrior p) m) :
    IntegralTests p D ↔ (row_rep P p).Simple ∧ row P p = integralRow p := by
  have a := integral_prior_smooth p
  have := a.poly
  have b := r.trans (integral_prior_label p)
  let e := integral_comparison p D (integral_prior_label p)
  have h := integral_iterates p
  have hn := nontrivial_match e
  rw [integral_tests_iff]
  constructor
  · rintro ⟨n,t⟩
    have s := (simple_match e).mpr (h.simple_iff.mpr (hn.mp n))
    exact ⟨(row_simple_iff P p D a b s).mpr t,
      (h.agrees_iff P).mpr ⟨TypeAPacket.compose (rowIdentification P p D a b t) e⟩⟩
  rintro ⟨s,u⟩
  obtain ⟨f⟩ := (h.agrees_iff P).mp u
  have k := (simple_match e).mpr ((simple_match f).mp s)
  exact ⟨k.1,(row_simple_iff P p D a b k).mp s⟩

theorem integral_simple_prior (s : (integralRep p).Simple) : (integralRep p.tail).Simple := by
  obtain ⟨D,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
  have n : Nontrivial (afterIntegral p D).V :=
    (nontrivial_match (integral_comparison p D (integral_prior_label p))).mpr s.1
  exact next_nonzero p D (integral_iterates p.tail) ((nontrivial_match (chosenStep p D)).mp n)

end BMSZ.Howe.SmoothTower
