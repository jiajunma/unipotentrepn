import CombUnipotent.Howe.IntegralAdjoint

/-!
# Adjointness of the induced intertwiners

The transpose uses the Haar factor. For identical measures, lifting
the smooth adjoint gives the smooth adjoint of the lift.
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
open Contragredient Heisenberg.TensorIdentification

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel Q Z n)
  (f : X.V →L[ℂ] Z.V) (hf : X.Intertwines Z f)
variable {H : Form X.V} {K : Form Z.V}
  (u : UnitaryForm (fun g ↦ operators X g) H) (v : UnitaryForm (fun g ↦ operators Z g) K)

theorem tensorMap_adjoint (w : CompletedTensor Z.V (Model Q.dim)) :
    Q.tensorMap (D.paired.transpose F.paired f hf)
        (CompletedTensor.conjMap (F.paired.realizeForm v) conjugation w) =
      CompletedTensor.conjMap (D.paired.realizeForm u) conjugation
        (Q.tensorMap (adjoint D.paired.left F.paired.left u v f hf) w) := by
  refine CompletedTensor.induct w (isClosed_eq
    ((Q.tensorMap (D.paired.transpose F.paired f hf)).continuous.comp
      (CompletedTensor.conjMap (F.paired.realizeForm v) conjugation).continuous)
    ((CompletedTensor.conjMap (D.paired.realizeForm u) conjugation).continuous.comp
      (Q.tensorMap (adjoint D.paired.left F.paired.left u v f hf)).continuous)) ?_ ?_
  · intro x y
    simp only [Function.comp_apply,CompletedTensor.conjMap_pure,Q.tensorMap_pure,
      transpose_realize u v f hf D.paired F.paired]
  · intro x y hx hy
    simp only [Function.comp_apply] at hx hy ⊢
    rw [map_add,map_add,map_add,map_add,hx,hy]

variable {μ ν : ℝ} (a : GrowthStep S.sig A.sig μ) (b : GrowthStep S.sig A.sig ν)
  (h : HasOrder Q.source X μ) (k : HasOrder Q.source Z ν)

theorem integralMap_adjoint_factor (y : F.left.V) (x : D.left.V) :
    F.metric b k v y (D.integralMap F f hf x) =
      (haarScalarFactor n m : ℝ) • D.metric a h u
        (F.integralMap D _ (adjoint_intertwines D.paired.left F.paired.left u v f hf) y) x := by
  obtain ⟨z,rfl⟩ := D.matrix.form.ker.mkQ_surjective x
  obtain ⟨w,rfl⟩ := F.matrix.form.ker.mkQ_surjective y
  refine (F.metric_class b k v w (Q.tensorMap f z)).trans ?_
  rw [D.move_integral F f hf,D.tensorMap_adjoint F f hf u v]
  exact congrArg ((haarScalarFactor n m : ℝ) • ·) (D.metric_class a h u _ _).symm

variable (L : IntegralModel Q Z m)

theorem integralMap_adjoint :
    adjoint D.smooth L.smooth (D.metric_unitary a h u) (L.metric_unitary b k v)
        _ (D.integralMap_intertwines L f hf) =
      L.integralMap D _ (adjoint_intertwines D.paired.left L.paired.left u v f hf) := by
  symm
  apply adjoint_unique
  intro y x
  have := A.native.localG
  have e := D.integralMap_adjoint_factor L f hf u v a b h k y x
  rw [haarScalarFactor_self,NNReal.coe_one,one_smul] at e
  exact e.symm

end IntegralModel
end BMSZ.Howe.SmoothTower
