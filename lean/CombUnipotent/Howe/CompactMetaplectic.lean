import CombUnipotent.Howe.CompactFirst
import CombUnipotent.Howe.StepTwo

/-!
# The same vacuum detects every compact metaplectic tie

One nonzero input on the first row works for every choice of the
next pair, contragredient and Haar measure.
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

variable {x : ℕ} (P : Choices) (p : Paint [x,x]) [CompactSpace (SourceGroup p).G]

theorem tie_vacuum (hm : p.kind = .M) :
    letI := (tail_smooth P p).poly
    ∃ y : (prior P p).V, y ≠ 0 ∧ ∀ Q : SchrödingerPair (TargetGroup p) (SourceGroup p),
      rowProjection P p Q (tail_smooth P p) (tail_label P p)
        (pureTensor y (Vacuum.vector Q.dim)) ≠ 0 ∧
      ∀ (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] (D : StepData p Q (prior P p) m),
        D.matrix.form.ker.mkQ (pureTensor y (Vacuum.vector Q.dim)) ≠ 0 ∧
        ∃ z v, (∫ k, D.J (inputAction p (prior P p) k y) z *
          Q.ω.coeff (1,k) (Vacuum.vector Q.dim) v ∂m) ≠ 0 := by
  have := (tail_smooth P p).poly
  have h : ¬Two.unitaryGrade (SourceGroup p).sig.kind := by
    rw [source_kind,hm]
    simp [Kind.dual,Two.unitaryGrade]
  obtain ⟨y,hy,hf⟩ := tie_fixed P p hm
  refine ⟨y,hy,fun Q ↦ ⟨?_,?_⟩⟩
  · let f := comparison P p Q (tail_smooth P p) (tail_label P p)
    intro hz
    apply Q.compact_vacuum_pure ((tail_smooth P p).twist (pre p)) h hy hf
    apply f.top.injective
    exact hz.trans (map_zero f.f).symm
  intro m _ D
  have hn := Q.compact_vacuum_integral D.matrix D.paired h (x := y) hy hf
  refine ⟨hn,?_⟩
  by_contra! hz
  apply hn
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (D.radical_iff _).mpr
  intro z v
  erw [D.matrix.formula]
  exact hz z v

include P in
theorem passes_tie (hm : p.kind = .M) : Passes p := by
  have := (tail_smooth P p).poly
  obtain ⟨y,_,h⟩ := tie_vacuum P p hm
  exact (compact_nonzero_passes P p (passes_first p.tail)).mpr
    (nontrivial_of_ne _ _ (h (P (row_pair p))).1)

end BMSZ.Howe.SmoothTower
