import CombUnipotent.Howe.CompactRecovery

/-!
# The full row and all its compact integral realizations

The oscillator column can be chosen before the measure and
contragredient are specified.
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
  [CompactSpace (SourceGroup p).G]
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))

theorem compact_step_integral :
    letI := (tail_smooth P p).poly
    ∃ (u : Model Q.dim) (R : (row_rep P p).V →L[ℂ] (prior P p).V),
      (∀ y, R (rowProjection P p Q (tail_smooth P p) (tail_label P p) (pureTensor y u)) = y) ∧
      ∀ (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] (D : StepData p Q (prior P p) m),
        ∃ T : (afterIntegral p D).V →L[ℂ] (prior P p).V,
          (∀ y, T (D.matrix.form.ker.mkQ (pureTensor y u)) = y) ∧
          ∀ z, T (D.matrix.form.ker.mkQ z) =
            R (rowProjection P p Q (tail_smooth P p) (tail_label P p) z) := by
  have a := tail_smooth P p
  have := a.poly
  obtain ⟨u,R,hR⟩ := compact_step_column P p Q
  refine ⟨u,R,hR,fun m _ D ↦ ?_⟩
  have hi := D.injective_iff.mpr (SchrödingerPair.compact_kernel D.matrix D.paired)
  let e := equivalence (rowIdentification P p D a (tail_label P p) hi)
  let T := R.comp e.symm.toContinuousLinearMap
  have ht (z) : T (D.matrix.form.ker.mkQ z) =
      R (rowProjection P p Q a (tail_label P p) z) := by
    have he : e (rowProjection P p Q a (tail_label P p) z) =
        D.matrix.form.ker.mkQ z := rowToIntegral_class P p D a (tail_label P p) z
    change R (e.symm (D.matrix.form.ker.mkQ z)) = _
    erw [← he,ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨T,fun y ↦ (ht _).trans (hR y),ht⟩

theorem compact_step_test :
    ∃ u : Model Q.dim, ∀ (m : Measure (SourceGroup p).G) [m.IsHaarMeasure]
        (D : StepData p Q (prior P p) m), ∀ y : (prior P p).V, y ≠ 0 →
      ∃ z v, (∫ k, D.J (inputAction p (prior P p) k y) z * Q.ω.coeff (1,k) u v ∂m) ≠ 0 := by
  have := (tail_smooth P p).poly
  obtain ⟨u,_,_,h⟩ := compact_step_integral P p Q
  refine ⟨u,fun m _ D y hy ↦ ?_⟩
  obtain ⟨T,ht,_⟩ := h m D
  by_contra! hz
  have hn : D.matrix.form.ker.mkQ (pureTensor y u) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (D.radical_iff _).mpr
    intro z v
    erw [D.matrix.formula]
    exact hz z v
  exact hy ((ht y).symm.trans ((congrArg T hn).trans (map_zero _)))

end BMSZ.Howe.SmoothTower
