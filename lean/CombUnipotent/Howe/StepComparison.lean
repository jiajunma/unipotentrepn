import CombUnipotent.Howe.StepRow

/-!
# Projection from the actual smooth row

Transport the integral projection through the two twists and the
equivalence with the representative used in the recursive definition.
The formula on completed tensors fixes the map uniquely.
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

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]
  (D : StepData p Q X m)
  [PolynormableSpace ℂ X.V] (a : CasselmanWallach Q.source (operators X))
  (e : row P p.tail = tag p.kind.dual p.tail.sign (label X))

def rowToIntegral : (row_rep P p).V →L[ℂ] (afterIntegral p D).V :=
  D.projection.comp (equivalence (comparison P p Q a e)).symm.toContinuousLinearMap

theorem rowToIntegral_class (z : CompletedTensor X.V (Model Q.dim)) :
    rowToIntegral P p D a e (rowProjection P p Q a e z) = D.matrix.form.ker.mkQ z := by
  let i := equivalence (comparison P p Q a e)
  change D.projection (i.symm (i ((differences Q.ω (inputAction p X)).mkQ z))) = _
  erw [ContinuousLinearEquiv.symm_apply_apply]
  exact D.projection_class _

theorem rowToIntegral_onto : Function.Surjective (rowToIntegral P p D a e) :=
  D.projection_onto.comp (equivalence (comparison P p Q a e)).symm.surjective

theorem rowToIntegral_open : IsOpenMap (rowToIntegral P p D a e) :=
  D.projection_open.comp (equivalence (comparison P p Q a e)).symm.isOpenMap

theorem rowToIntegral_equivariant :
    (row_rep P p).Intertwines (afterIntegral p D) (rowToIntegral P p D a e) := by
  intro g w
  let i := equivalence (comparison P p Q a e)
  obtain ⟨v,rfl⟩ := i.surjective w
  have hi : (row_rep P p).act g (i v) = i ((calculation p Q X).act g v) :=
    ((comparison P p Q a e).intertwines g v).symm
  change D.projection (i.symm ((row_rep P p).act g (i v))) =
    (post p).val g • D.left.act g (D.projection (i.symm (i v)))
  rw [hi,ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  change D.projection ((post p).val g • full Q.ω (inputAction p X) g v) = _
  erw [map_smul]
  exact congrArg ((post p).val g • ·) (D.projection_equivariant g v)

theorem rowToIntegral_injective :
    Function.Injective (rowToIntegral P p D a e) ↔ Function.Injective D.projection := by
  let i := equivalence (comparison P p Q a e)
  refine ⟨?_,fun h ↦ h.comp i.symm.injective⟩
  intro h u v huv
  apply i.injective
  apply h
  change D.projection (i.symm (i u)) = D.projection (i.symm (i v))
  erw [i.symm_apply_apply,i.symm_apply_apply]
  exact huv

end BMSZ.Howe.SmoothTower
