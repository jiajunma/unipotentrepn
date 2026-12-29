import CombUnipotent.Analysis.NativeStarIso

/-! # Transport of the bilinear form (7.4) on the completed tensors -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual.PairedEquiv
open MeasureTheory Symplectic CompletedTensor

variable {G R : Type*} [Group G] [Group R] [MeasurableSpace G]
  {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  {α : R →* (U →L[ℂ] U)} {β : R →* (V →L[ℂ] V)} {B : Pairing U V}
  {ρ : R →* (W →L[ℂ] W)} {σ : R →* (Z →L[ℂ] Z)} {C : Pairing W Z}
  {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {dg : Measure G} {A : G → Pairing E F} {M : G → Pairing U V}
  {P : Seminorm ℂ (CompletedTensor E U)} {Q : Seminorm ℂ (CompletedTensor F V)} {c : ℝ}
  {P' : Seminorm ℂ (CompletedTensor E W)} {Q' : Seminorm ℂ (CompletedTensor F Z)} {c' : ℝ}

theorem star_value (e : PairedEquiv α β B ρ σ C) (j : G →* R)
    (I : MatrixIntegral dg A M P Q c)
    (hM : ∀ g u v, M g u v = B (α (j g) u) v)
    (L : MatrixIntegral dg A (fun g ↦ coefficients ρ C (j g)) P' Q' c')
    (x : CompletedTensor E U) (y : CompletedTensor F V) :
    L.form (map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap x)
      (map (ContinuousLinearMap.id ℂ F) e.right.toContinuousLinearMap y) = I.form x y := by
  let f := map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap
  let g := map (ContinuousLinearMap.id ℂ F) e.right.toContinuousLinearMap
  let J := ((L.form.comp f.toLinearMap).flip.comp g.toLinearMap).flip
  have hv : J = I.form := by
    apply tensor_ext J I.form
      (L.continuous_form.comp (f.continuous.prodMap g.continuous)) I.continuous_form
    intro a u b v
    change L.form (f (pureTensor a u)) (g (pureTensor b v)) = _
    simp only [f,g,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,
      I.formula,L.formula,hM]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t ↦ ?_
    exact congrArg (A t a b * ·) (e.coeff (j t) u v)
  exact congrArg (fun J ↦ J x y) hv

end BMSZ.Analysis.QuotientDual.PairedEquiv
