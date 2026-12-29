import CombUnipotent.Howe.IterateRadical

/-!
# Equivalence of the integral actions on different models

The identification acts on every tensor class by the product of
the equivalences. In particular it preserves the vacuum column.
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

open MeasureTheory.Measure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace IntegralModel
variable {S A : ClassicalGroup} {Q R : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel R Z n)
  (T : OscillatorMatch Q R) (e : X.V ≃L[ℂ] Z.V)
  (he : ∀ g x, e (X.act g x) = Z.act g (e x))

theorem target_transport (g : S.G) (z : CompletedTensor X.V (Model Q.dim)) :
    CompletedTensor.congr e T.e ((Symplectic.target Q.ω).onTensor X.V g z) =
      (Symplectic.target R.ω).onTensor Z.V g (CompletedTensor.congr e T.e z) := by
  let t := (CompletedTensor.congr e T.e).toContinuousLinearMap
  suffices h : t.comp ((Symplectic.target Q.ω).onTensor X.V g) =
      ((Symplectic.target R.ω).onTensor Z.V g).comp t from DFunLike.congr_fun h z
  apply CompletedTensor.ext
  intro x u
  change CompletedTensor.congr e T.e ((Symplectic.target Q.ω).onTensor X.V g (pureTensor x u)) =
    (Symplectic.target R.ω).onTensor Z.V g (CompletedTensor.congr e T.e (pureTensor x u))
  rw [CompletedTensor.congr_pure,Target.onTensor_pure,Target.onTensor_pure,CompletedTensor.congr_pure]
  exact congrArg (pureTensor (e x)) (T.equivariant (g,1) u)

include he

theorem compare_models :
    ∃ i : Action.Match D.left F.left, ∀ z,
      i.f (D.matrix.form.ker.mkQ z) = F.matrix.form.ker.mkQ (CompletedTensor.congr e T.e z) := by
  obtain ⟨i,h⟩ := D.quotient_transport F T e he
  refine ⟨matchOfEquiv i ?_,h⟩
  intro g y
  obtain ⟨z,rfl⟩ := D.matrix.form.ker.mkQ_surjective y
  change i (D.matrix.form.ker.mkQ ((Symplectic.target Q.ω).onTensor X.V g z)) =
    F.left.act g (i (D.matrix.form.ker.mkQ z))
  rw [h,h,target_transport]
  rfl

theorem compare_vacuum :
    ∃ i : Action.Match D.left F.left, ∀ x,
      i.f (D.matrix.form.ker.mkQ (pureTensor x (Vacuum.vector Q.dim))) =
        F.matrix.form.ker.mkQ (pureTensor (e x) (Vacuum.vector R.dim)) := by
  obtain ⟨T⟩ := oscillator_match Q R
  obtain ⟨i,h⟩ := D.compare_models F T e he
  refine ⟨i,fun x ↦ ?_⟩
  rw [h,CompletedTensor.congr_pure,T.vacuum]

omit he in
theorem equivalent (a : Action.Match X Z) : Nonempty (Action.Match D.left F.left) := by
  obtain ⟨T⟩ := oscillator_match Q R
  obtain ⟨i,_⟩ := D.compare_models F T (equivalence a) (intertwines a)
  exact ⟨i⟩

end IntegralModel

end BMSZ.Howe.SmoothTower
