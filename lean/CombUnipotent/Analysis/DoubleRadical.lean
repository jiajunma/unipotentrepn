import CombUnipotent.Analysis.DoubleComparison
import CombUnipotent.Analysis.OpenCellQuotient
import CombUnipotent.Analysis.TensorQuotientMap

/-! # Pullbacks of the two radicals and the canonical map in (7.7) -/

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

/-- Testing against a dense image on the dual side detects the full
left kernel. Surjectivity on that side is unnecessary. -/
theorem pulled_radical {S : Pairing E F} {T : Pairing U V}
    {L : E →L[ℂ] U} {R : F →L[ℂ] V}
    (h : ∀ x y, S x y = T (L x) (R y)) (hr : DenseRange R)
    (ht : Continuous fun z : U × V ↦ T z.1 z.2) :
    S.ker = (T.ker.mkQL.comp L).toLinearMap.ker := by
  ext x
  change S x = 0 ↔ Submodule.Quotient.mk (L x) = (0 : U ⧸ T.ker)
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  constructor
  · intro hx
    have he : (T (L x)) ∘ R = (fun _ ↦ (0 : ℂ)) ∘ R := by
      funext y
      exact (h x y).symm.trans (DFunLike.congr_fun hx y)
    have hc : Continuous (T (L x)) := ht.comp (continuous_const.prodMk continuous_id)
    exact LinearMap.ext (congrFun (hr.equalizer hc continuous_const he))
  · intro ht
    exact LinearMap.ext fun y ↦ (h x y).trans (DFunLike.congr_fun ht _)

theorem pulled_quotient [IsTopologicalAddGroup U] {S : Pairing E F} {T : Pairing U V}
    {L : E →L[ℂ] U} {R : F →L[ℂ] V}
    (h : ∀ x y, S x y = T (L x) (R y)) (hr : DenseRange R)
    (ht : Continuous fun z : U × V ↦ T z.1 z.2)
    (ho : IsOpenMap L) (hs : Function.Surjective L) :
    ∃ e : (E ⧸ S.ker) ≃L[ℂ] (U ⧸ T.ker), ∀ u, e (S.ker.mkQ u) = T.ker.mkQ (L u) :=
  OpenCell.quotient_exact (L := T.ker.mkQL.comp L) (pulled_radical h hr ht)
    (T.ker.mkQ_surjective.comp hs) (T.ker.isOpenMap_mkQ.comp ho)

namespace Iterations

variable (I : Iterations dh dg P Q D M N)

theorem dense_left_dual : DenseRange I.fromLeftDual :=
  CompletedTensor.map_denseRange _ (ContinuousLinearMap.id ℂ Z)
    (I.source.form e).flip.ker.mkQ_surjective Function.surjective_id

theorem dense_right_dual : DenseRange I.fromRightDual :=
  (CompletedTensor.map_denseRange (ContinuousLinearMap.id ℂ U) (I.target.projDual i)
    Function.surjective_id (I.target.form i).flip.ker.mkQ_surjective).comp
      CompletedTensor.assoc.surjective.denseRange (ContinuousLinearMap.continuous _)

variable [SFinite dh] [SFinite dg] (K : DoubleIntegral dh dg A B C)

theorem radicals :
    K.form.ker = (I.left.form.ker.mkQL.comp I.fromLeft).toLinearMap.ker ∧
    K.form.ker = (I.right.form.ker.mkQL.comp I.fromRight).toLinearMap.ker :=
  ⟨pulled_radical (I.fromLeft_pair K) I.dense_left_dual I.left.continuous_form,
    pulled_radical (I.fromRight_pair K) I.dense_right_dual I.right.continuous_form⟩

abbrev LeftLift := _ ⧸ I.left.form.ker
abbrev RightLift := _ ⧸ I.right.form.ker

include K in
/-- Both lift orders are topologically the quotient by the same left kernel. -/
theorem identify (hl : IsOpenMap I.fromLeft ∧ Function.Surjective I.fromLeft)
    (hr : IsOpenMap I.fromRight ∧ Function.Surjective I.fromRight) :
    ∃ e : I.LeftLift ≃L[ℂ] I.RightLift,
      ∀ a, e (I.left.form.ker.mkQ (I.fromLeft a)) = I.right.form.ker.mkQ (I.fromRight a) := by
  obtain ⟨l, el⟩ := pulled_quotient (I.fromLeft_pair K) I.dense_left_dual
    I.left.continuous_form hl.1 hl.2
  obtain ⟨r, er⟩ := pulled_quotient (I.fromRight_pair K) I.dense_right_dual
    I.right.continuous_form hr.1 hr.2
  exact ⟨l.symm.trans r, fun a ↦ by rw [← el, ContinuousLinearEquiv.trans_apply,
    l.symm_apply_apply, er]⟩

omit [SFinite dh] [SFinite dg] in
/-- The isomorphism intertwines each common operator on the original tensor. -/
theorem equivariant (hl : Function.Surjective I.fromLeft)
    {φ : I.LeftLift ≃L[ℂ] I.RightLift}
    (hφ : ∀ a, φ (I.left.form.ker.mkQ (I.fromLeft a)) = I.right.form.ker.mkQ (I.fromRight a))
    (T : Triple E F J → Triple E F J) (L : I.LeftLift → I.LeftLift) (R : I.RightLift → I.RightLift)
    (hL : ∀ a, L (I.left.form.ker.mkQ (I.fromLeft a)) = I.left.form.ker.mkQ (I.fromLeft (T a)))
    (hR : ∀ a, R (I.right.form.ker.mkQ (I.fromRight a)) = I.right.form.ker.mkQ (I.fromRight (T a)))
    (x) : φ (L x) = R (φ x) := by
  obtain ⟨a, rfl⟩ := (I.left.form.ker.mkQ_surjective.comp hl) x
  simp only [Function.comp_apply, hL, hφ, hR]

end Iterations
end BMSZ.Analysis
