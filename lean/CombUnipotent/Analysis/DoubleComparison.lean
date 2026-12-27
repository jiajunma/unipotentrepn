import CombUnipotent.Analysis.DoubleIntegral
import CombUnipotent.Analysis.TensorAssoc

/-! # Comparison of the two pairings of Proposition 7.4 on the original triple -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}

/-- The six entries can be checked one simple tensor at a time. -/
theorem triple_ext (D D' : Pairing (Triple E F J) (Triple U V Z))
    (h : Continuous fun z : Triple E F J × Triple U V Z ↦ D z.1 z.2)
    (h' : Continuous fun z : Triple E F J × Triple U V Z ↦ D' z.1 z.2)
    (he : ∀ x y j u v z, D (triple x y j) (triple u v z) = D' (triple x y j) (triple u v z))
    (a b) : D a b = D' a b := by
  have ha (w) : Continuous (D.flip w) := h.comp (continuous_id.prodMk continuous_const)
  have ha' (w) : Continuous (D'.flip w) := h'.comp (continuous_id.prodMk continuous_const)
  refine DFunLike.congr_fun (CompletedTensor.ext_left
    (⟨D.flip b, ha b⟩ : Triple E F J →L[ℂ] ℂ) ⟨D'.flip b, ha' b⟩ ?_) a
  intro x y j
  let p := triple x y j
  have hc : Continuous (D p) := h.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous (D' p) := h'.comp (continuous_const.prodMk continuous_id)
  exact DFunLike.congr_fun (CompletedTensor.ext_left
    (⟨D p, hc⟩ : Triple U V Z →L[ℂ] ℂ) ⟨D' p, hc'⟩ (he x y j)) b

namespace Iterations
variable (I : Iterations dh dg P Q D M N)

/-- First lift in the source group. -/
def fromLeft : Triple E F J →L[ℂ] CompletedTensor (I.source.Left e) J :=
  CompletedTensor.map (I.source.proj e) (ContinuousLinearMap.id ℂ J)

def fromLeftDual : Triple U V Z →L[ℂ] CompletedTensor (I.source.Right e) Z :=
  CompletedTensor.map (I.source.projDual e) (ContinuousLinearMap.id ℂ Z)

/-- First lift of the trivial representation in the intermediate group. -/
def fromRight : Triple E F J →L[ℂ] CompletedTensor E (I.target.Left i) :=
  (CompletedTensor.map (ContinuousLinearMap.id ℂ E) (I.target.proj i)).comp
    CompletedTensor.assoc.toContinuousLinearMap

def fromRightDual : Triple U V Z →L[ℂ] CompletedTensor U (I.target.Right i) :=
  (CompletedTensor.map (ContinuousLinearMap.id ℂ U) (I.target.projDual i)).comp
    CompletedTensor.assoc.toContinuousLinearMap

variable [SFinite dh] [SFinite dg] (K : DoubleIntegral dh dg A B C)

theorem fromLeft_pair (x y) :
    K.form x y = I.left.form (I.fromLeft x) (I.fromLeftDual y) := by
  let T := ((I.left.form.comp I.fromLeft.toLinearMap).flip.comp I.fromLeftDual.toLinearMap).flip
  have hc : Continuous fun z : Triple E F J × Triple U V Z ↦ T z.1 z.2 :=
    I.left.continuous_form.comp (I.fromLeft.continuous.prodMap I.fromLeftDual.continuous)
  refine triple_ext K.form T K.continuous hc ?_ x y
  intro a b j u v z
  rw [(K.orders _ _).1]
  change _ = I.left.form (I.fromLeft (triple a b j)) (I.fromLeftDual (triple u v z))
  simp_rw [K.pure]
  simp only [fromLeft, fromLeftDual, triple, CompletedTensor.map_pure, ContinuousLinearMap.id_apply]
  exact (I.left_formula a b j u v z).symm

theorem fromRight_pair (x y) :
    K.form x y = I.right.form (I.fromRight x) (I.fromRightDual y) := by
  let T := ((I.right.form.comp I.fromRight.toLinearMap).flip.comp I.fromRightDual.toLinearMap).flip
  have hc : Continuous fun z : Triple E F J × Triple U V Z ↦ T z.1 z.2 :=
    I.right.continuous_form.comp (I.fromRight.continuous.prodMap I.fromRightDual.continuous)
  refine triple_ext K.form T K.continuous hc ?_ x y
  intro a b j u v z
  rw [(K.orders _ _).2]
  change _ = I.right.form (I.fromRight (triple a b j)) (I.fromRightDual (triple u v z))
  simp_rw [K.pure]
  simp only [fromRight, fromRightDual, triple, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, CompletedTensor.assoc_pure, CompletedTensor.map_pure,
    ContinuousLinearMap.id_apply]
  exact (I.right_formula a b j u v z).symm

end Iterations
end BMSZ.Analysis
