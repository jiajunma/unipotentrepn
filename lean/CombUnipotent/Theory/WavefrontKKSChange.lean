import CombUnipotent.Theory.WavefrontKKSGram

/-! # Jacobian factor for a possibly singular transition derivative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem kksPullback_chain {φ : E → Chart V} {ψ : F → Chart V} {r : E → F}
    {x : E} (C : ClassicalSpace V) (he : φ =ᶠ[𝓝 x] ψ ∘ r)
    (hψ : DifferentiableAt ℝ ψ (r x)) (hr : DifferentiableAt ℝ r x) :
    kksPullback C φ x = (kksPullback C ψ (r x)).comp
      (fderiv ℝ r x).toLinearMap (fderiv ℝ r x).toLinearMap := by
  unfold kksPullback
  rw [he.fderiv_eq,fderiv_comp _ hψ hr,he.eq_of_nhds]
  rfl

theorem kksGram_chain {φ ψ : E → Chart V} {r : E → E}
    {x : E} (C : ClassicalSpace V) (b : Basis ι ℝ E) (he : φ =ᶠ[𝓝 x] ψ ∘ r)
    (hψ : DifferentiableAt ℝ ψ (r x)) (hr : DifferentiableAt ℝ r x) :
    kksGram C b φ x = kksGram C b ψ (r x) * |LinearMap.det (fderiv ℝ r x).toLinearMap| := by
  rw [kksGram,kksPullback_chain C he hψ hr,BilinForm.toMatrix_comp b b,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,abs_mul,abs_mul,
    show ∀ x y : ℝ, x * y * x = y * x ^ 2 by intros;ring,
    Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq (abs_nonneg _),kksGram,div_mul_eq_mul_div]

theorem kksGram_equiv {ψ : F → Chart V} {x : E}
    (C : ClassicalSpace V) (b : Basis ι ℝ E) (d : Basis κ ℝ F)
    (L : E ≃L[ℝ] F) (e : ι ≃ κ) (hl : ∀ i, L (b i) = d (e i))
    (hψ : DifferentiableAt ℝ ψ (L x)) :
    kksGram C b (ψ ∘ L) x = kksGram C d ψ (L x) := by
  have he : LinearMap.BilinForm.toMatrix b (kksPullback C (ψ ∘ L) x) =
      (LinearMap.BilinForm.toMatrix d (kksPullback C ψ (L x))).submatrix e e := by
    rw [kksPullback_chain C EventuallyEq.rfl hψ L.differentiableAt]
    ext i j
    rw [BilinForm.toMatrix_apply,BilinForm.comp_apply,Matrix.submatrix_apply,
      BilinForm.toMatrix_apply]
    change kksPullback C ψ (L x) (fderiv ℝ L x (b i)) (fderiv ℝ L x (b j)) = _
    rw [L.hasFDerivAt.fderiv]
    exact congrArg₂ (fun u v ↦ kksPullback C ψ (L x) u v) (hl i) (hl j)
  rw [kksGram,kksGram,he,Matrix.det_submatrix_equiv_self,Fintype.card_congr e]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
