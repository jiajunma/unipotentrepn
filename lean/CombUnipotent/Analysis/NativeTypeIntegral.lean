import CombUnipotent.Analysis.NativeWeylChains
import CombUnipotent.Analysis.IntegralFockConvolve
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-!
# Compact convolution in an algebraic polynomial type

Integrate only finite sums of scalar functions times polynomials.
All algebraic linear functionals commute with these averages. A
one-dimensional vacuum character can therefore be absorbed in the
kernel before applying the untwisted calculation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MeasureTheory Module QuotientDual OrbitFibre.Covariants

variable {K ι : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (r : PolynomialMotion K ι)

theorem PolynomialMotion.weighted (p : Pol ι) {f : K → ℂ} (hf : Continuous f) :
    FiniteMap (fun k ↦ f k • r.op k⁻¹ p) := by
  obtain ⟨J, t, v, a, ha, hn⟩ := r.finite p
  refine ⟨J, t, v, fun j k ↦ f k * a j k⁻¹,
    fun j ↦ hf.mul ((ha j).comp continuous_inv), fun k ↦ ?_⟩
  dsimp only at hn ⊢
  rw [hn, Finset.smul_sum]
  simp only [smul_smul]

variable [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  {S : Submodule ℂ (K → ℂ)}

theorem PolynomialMotion.convolve (hs : ∀ f ∈ S, Continuous f) (p : Pol ι) :
    ∃ T : copies S r.op, ∀ f (L : Dual ℂ (Pol ι)),
      L (T.val f) = ∫ k, f.val k * L (r.op k⁻¹ p) ∂dk := by
  choose v h using fun f : S ↦ (r.weighted p (hs _ f.prop)).exists_integral dk
  have hv (f : S) (L : Dual ℂ (Pol ι)) :
      L (v f) = ∫ k, f.val k * L (r.op k⁻¹ p) ∂dk := by
    simpa only [map_smul, smul_eq_mul] using h f L
  have hi (L : Dual ℂ (Pol ι)) (f : S) :
      Integrable (fun k ↦ f.val k * L (r.op k⁻¹ p)) dk :=
    ((hs _ f.prop).mul (((r.finite p).scalar L).comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : S →ₗ[ℂ] Pol ι := {
    toFun := v
    map_add' f g := by
      apply dual_ext
      intro L
      simp only [map_add, hv, Submodule.coe_add, Pi.add_apply, add_mul, integral_add (hi L f) (hi L g)]
    map_smul' c f := by
      apply dual_ext
      intro L
      simp only [map_smul, hv, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_assoc, integral_const_mul] }
  refine ⟨⟨T, ?_⟩, hv⟩
  intro a f g he
  apply dual_ext
  intro L
  change L (v g) = (L.comp (r.op a)) (v f)
  rw [hv, hv, ← integral_mul_right_eq_self (fun k ↦ f.val k * (L.comp (r.op a))
    (r.op k⁻¹ p)) a]
  apply integral_congr_ae
  filter_upwards with k
  simp only [he, mul_inv_rev, LinearMap.comp_apply, ← r.mul, mul_inv_cancel_left]

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  (φ : Pol ι →ₗ[ℂ] X) (π : K →* (X →L[ℂ] X)) (χ : K →* ℂ)
  (hc : Continuous χ) (he : ∀ k p, π k (φ p) = χ k • φ (r.op k p))

omit [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] in
theorem character_kernel (χ : K →* ℂ) : FiniteKernel χ := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ({⇑χ} : Set (K → ℂ)))
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨χ a, funext fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]⟩

include hc he in
theorem PolynomialMotion.twisted {κ : K → ℂ} (hκ : Continuous κ) (hf : FiniteKernel κ) :
    ∃ (S : Submodule ℂ (K → ℂ)) (_ : FiniteDimensional ℂ S) (a : S),
      (∀ k f, f ∈ S → (fun j ↦ f (j*k)) ∈ S) ∧
      ∀ p, ∃ q ∈ r.atKernel a, ∀ L : X →L[ℂ] ℂ,
        L (φ q) = ∫ k, κ k * L (π k⁻¹ (φ p)) ∂dk := by
  have hinv := StarExact.inverse_kernel (character_kernel χ)
  obtain ⟨S, hS, hm, hs, ht⟩ := kernels (hκ.mul (hc.comp continuous_inv)) (OpenCell.Kernels.mul hf hinv)
  let a : S := ⟨_, hm⟩
  refine ⟨S, hS, a, ht, fun p ↦ ?_⟩
  obtain ⟨T, hT⟩ := r.convolve dk hs p
  refine ⟨T.val a, ⟨T.val, T.prop, rfl⟩, fun L ↦ ?_⟩
  change (L.toLinearMap.comp φ) (T.val a) = _
  rw [hT]
  apply integral_congr_ae
  filter_upwards with k
  rw [he, map_smul, smul_eq_mul, ← mul_assoc]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Fock
