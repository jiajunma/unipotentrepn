import CombUnipotent.Howe.CompactTieColumn

/-!
# A column and continuous retraction on every compact painted step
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

variable {x : ℕ} {xs : DualPart} (P : Choices)

theorem fits_first (p : Paint [x]) : FitsPolarization p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (first_source p) with h|h
  · exact zero_fits p h
  have a := (TargetGroup p).sig.valid
  have b := source_one_target p h
  rw [target_kind,source_one_kind p h] at a
  change (TargetGroup p).sig.p = (TargetGroup p).sig.q at a
  unfold Signature.dim at h b
  unfold FitsPolarization
  omega

variable (p : Paint (x :: xs)) [CompactSpace (SourceGroup p).G]

theorem compact_step_column (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    letI := (tail_smooth P p).poly
    ∃ (u : Model Q.dim) (R : (row_rep P p).V →L[ℂ] (prior P p).V),
      ∀ y, R (rowProjection P p Q (tail_smooth P p) (tail_label P p) (pureTensor y u)) = y := by
  by_cases h : FitsPolarization p
  · exact compact_row_column P p h Q
  cases xs with
  | nil => exact (h (fits_first p)).elim
  | cons y ys =>
    have e := mt (compact_fits_iff p).mpr h
    push Not at e
    have he := (successive p).ordered.antisymm e.2
    subst y
    exact ⟨Vacuum.vector Q.dim,compact_tie_column P p e.1 Q⟩

theorem compact_step_nonzero : Nontrivial (row_rep P p).V := by
  have n := (passes_full P p.tail (compact_tail_passes p)).1.1
  have := (prior_nonzero P p).mpr n
  have := (tail_smooth P p).poly
  obtain ⟨u,R,hR⟩ := compact_step_column P p (P (row_pair p))
  obtain ⟨x,hx⟩ := exists_ne (0 : (prior P p).V)
  exact ⟨_,0,fun e ↦ hx ((hR x).symm.trans ((congrArg R e).trans (map_zero _)))⟩

theorem passes_compact_all : Passes p :=
  (compact_nonzero_passes standard p (compact_tail_passes p)).mpr
    (compact_step_nonzero standard p)

end BMSZ.Howe.SmoothTower
