import CombUnipotent.Howe.CompactIntegralColumn
import CombUnipotent.Howe.IterateAll

/-!
# Nonvanishing and agreement on a painted compact step

The common column survives both character twists and the
identification with the named representative of the row.
On a compact step the kernel test is automatic.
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

variable {x : ℕ} {xs : DualPart} (P : Choices) (p : Paint (x :: xs))

/-- The two inequalities for the polarization on the *actual* source
and target in the step. -/
def FitsPolarization : Prop :=
  (SourceGroup p).sig.p ≤ (TargetGroup p).sig.q ∧
    (SourceGroup p).sig.q ≤ (TargetGroup p).sig.p

variable [CompactSpace (SourceGroup p).G]

theorem compact_row_column (h : FitsPolarization p)
    (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    letI := (tail_smooth P p).poly
    ∃ (u : Model Q.dim) (R : (row_rep P p).V →L[ℂ] (prior P p).V),
      ∀ x, R (rowProjection P p Q (tail_smooth P p) (tail_label P p)
        (pureTensor x u)) = x := by
  have := (tail_smooth P p).poly
  let i := equivalence (comparison P p Q (tail_smooth P p) (tail_label P p))
  obtain ⟨u,R,hR⟩ := Q.compact_surjective_column (before_genuine P p)
    (Q.polarization_iff.mpr h) ((tail_smooth P p).twist (pre p))
  refine ⟨u,R.comp i.symm.toContinuousLinearMap,fun x ↦ ?_⟩
  change R (i.symm (i ((differences Q.ω (inputAction p (prior P p))).mkQ (pureTensor x u)))) = _
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact hR x

theorem compact_row_nonzero (h : FitsPolarization p) (n : Nontrivial (row_rep P p.tail).V) :
    Nontrivial (row_rep P p).V := by
  have := (prior_nonzero P p).mpr n
  have := (tail_smooth P p).poly
  obtain ⟨u,R,hR⟩ := compact_row_column P p h (P (row_pair p))
  obtain ⟨x,hx⟩ := exists_ne (0 : (prior P p).V)
  exact ⟨_,0,fun e ↦ hx ((hR x).symm.trans ((congrArg R e).trans (map_zero _)))⟩

theorem compact_nonzero_passes (t : Passes p.tail) :
    Passes p ↔ Nontrivial (row_rep P p).V := by
  refine ⟨fun e ↦ (passes_full P p e).1.1,fun hn ↦ ?_⟩
  obtain ⟨D,_,_⟩ := integral_data p (standard (row_pair p)) (SourceGroup p).dg
  have a := integral_prior_smooth p
  have := a.poly
  have b := (passes_full P p.tail t).2.trans (integral_prior_label p)
  have hi := D.injective_iff.mpr (SchrödingerPair.compact_kernel D.matrix D.paired)
  have n := (nontrivial_match (rowIdentification P p D a b hi)).mp hn
  exact (passes_step p D).mpr ⟨t,(integral_tests_iff p D).mpr ⟨n,hi⟩⟩

theorem passes_compact (t : Passes p.tail) (h : FitsPolarization p) : Passes p :=
  (compact_nonzero_passes standard p t).mpr
    (compact_row_nonzero standard p h (passes_full standard p.tail t).1.1)

theorem compact_integral_tests (t : Passes p.tail) (h : FitsPolarization p)
    {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (integralPrior p) m) :
    IntegralTests p D :=
  ((passes_step p D).mp (passes_compact p t h)).2

end BMSZ.Howe.SmoothTower
