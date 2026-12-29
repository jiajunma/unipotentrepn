import CombUnipotent.Howe.ProjectionIntegral
import CombUnipotent.Howe.IntegralRowMetric
import CombUnipotent.Howe.StepPrior

/-!
# The open quotient on an actual painted history

Use the given preceding row, with no change of source model. The two
characters are those prescribed by the deletion. The second is inverted
on the right. All statements refer to the same continuous map.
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

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {m : Measure (SourceGroup p).G} [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

abbrev project : (row_rep P p).V →L[ℂ] (afterIntegral p D).V :=
  letI := (tail_smooth P p).poly
  rowToIntegral P p D (tail_smooth P p) (tail_label P p)

abbrev fullClass (Q : SchrödingerPair (TargetGroup p) (SourceGroup p)) :
    CompletedTensor (prior P p).V (Model Q.dim) →L[ℂ] (row_rep P p).V :=
  letI := (tail_smooth P p).poly
  rowProjection P p Q (tail_smooth P p) (tail_label P p)

theorem project_class (z : CompletedTensor (prior P p).V (Model Q.dim)) :
    project P p D (fullClass P p Q z) = D.matrix.form.ker.mkQ z := by
  have := (tail_smooth P p).poly
  exact rowToIntegral_class P p D (tail_smooth P p) (tail_label P p) z

theorem project_equivariant :
    (row_rep P p).Intertwines (afterIntegral p D) (project P p D) := by
  have := (tail_smooth P p).poly
  exact rowToIntegral_equivariant P p D (tail_smooth P p) (tail_label P p)

theorem project_onto : Function.Surjective (project P p D) := by
  have := (tail_smooth P p).poly
  exact rowToIntegral_onto P p D (tail_smooth P p) (tail_label P p)

theorem project_open : IsOpenMap (project P p D) := by
  have := (tail_smooth P p).poly
  exact rowToIntegral_open P p D (tail_smooth P p) (tail_label P p)

theorem project_injective :
    Function.Injective (project P p D) ↔ Function.Injective D.projection := by
  have := (tail_smooth P p).poly
  exact rowToIntegral_injective P p D (tail_smooth P p) (tail_label P p)

def rowKernel : Invariant (operators (row_rep P p)) :=
  kernel (q := project P p D) (r := operators (afterIntegral p D)) (project_equivariant P p D)

theorem rowKernel_val : (rowKernel P p D).val = (project P p D).ker := rfl

theorem project_head (s : (row_rep P p.tail).Simple) (u : Unitarizable (afterIntegral p D))
    (n : Nontrivial (afterIntegral p D).V) :
    (afterIntegral p D).Simple ∧
    ∀ N : Invariant (operators (row_rep P p)),
      MaximalIn (whole (operators (row_rep P p))) N ↔ N.val = (project P p D).ker := by
  have t := row_positive P p s (Y := afterIntegral p D)
    ⟨_,project_equivariant P p D,project_onto P p D,project_open P p D⟩ u n
  exact ⟨t,simple_kernel (Z := row_rep P p) (Y := afterIntegral p D)
    (row_kernel P p s) t (project_equivariant P p D) (project_onto P p D) (project_open P p D)⟩

end BMSZ.Theory.Paper.Howe
