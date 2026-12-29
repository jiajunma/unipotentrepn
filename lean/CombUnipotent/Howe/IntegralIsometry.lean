import CombUnipotent.Howe.IntegralExact

/-!
# Isometries and independent normalizations

The sole change of scale in the two lifted inner products comes
from the two measures. This also compares different prescribed
source duals and different continuous bounds for the integral.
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
open Contragredient

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A}
  {X Z : Action A.G} {m n : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  (D : IntegralModel Q X m) (F : IntegralModel Q Z n)
  (f : X.V →L[ℂ] Z.V) (hf : X.Intertwines Z f)
variable {H : Form X.V} {K : Form Z.V}
  (u : UnitaryForm (fun g ↦ operators X g) H) (v : UnitaryForm (fun g ↦ operators Z g) K)

theorem integralMap_leftInverse (g : Z.V →L[ℂ] X.V) (hg : Z.Intertwines X g)
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (F.integralMap D g hg) (D.integralMap F f hf) := by
  have e : g.comp f = ContinuousLinearMap.id ℂ X.V := ContinuousLinearMap.ext h
  have i : X.Intertwines X (g.comp f) := fun a x ↦
    (congrArg g (hf a x)).trans (hg a (f x))
  have m := D.integralMap_comp F f hf D g hg i
  have z : D.integralMap D (g.comp f) i = ContinuousLinearMap.id ℂ _ := by
    generalize g.comp f = r at e i ⊢
    subst r
    exact D.integralMap_id
  exact fun x ↦ DFunLike.congr_fun (m.symm.trans z) x

variable {μ ν : ℝ} (a : GrowthStep S.sig A.sig μ) (b : GrowthStep S.sig A.sig ν)
  (h : HasOrder Q.source X μ) (k : HasOrder Q.source Z ν)

theorem integralMap_scale (he : ∀ x y, K (f x) (f y) = H x y) (x y : D.left.V) :
    F.metric b k v (D.integralMap F f hf x) (D.integralMap F f hf y) =
      (haarScalarFactor n m : ℝ) • D.metric a h u x y := by
  have l := adjoint_left_inverse D.paired.left F.paired.left u v f hf he
  have i := adjoint_intertwines D.paired.left F.paired.left u v f hf
  exact (D.integralMap_adjoint_factor F f hf u v a b h k _ _).trans
    (congrArg (fun z ↦ (haarScalarFactor n m : ℝ) • D.metric a h u z y)
      (D.integralMap_leftInverse F f hf _ i l x))

theorem integralMap_isometry (L : IntegralModel Q Z m)
    (he : ∀ x y, K (f x) (f y) = H x y) (x y : D.left.V) :
    L.metric b k v (D.integralMap L f hf x) (D.integralMap L f hf y) =
      D.metric a h u x y := by
  have := A.native.localG
  have e := D.integralMap_scale L f hf u v a b h k he x y
  rwa [haarScalarFactor_self,NNReal.coe_one,one_smul] at e

theorem metric_change_dual (L : IntegralModel Q X m) (x y : D.left.V) :
    let e := D.integralMap L (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)
    L.metric a h u (e x) (e y) = D.metric a h u x y :=
  D.integralMap_isometry (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)
    u u a a h h L (fun _ _ ↦ rfl) x y

end IntegralModel
end BMSZ.Howe.SmoothTower
