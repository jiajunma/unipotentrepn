import CombUnipotent.Analysis.NativeRallisDilationAverage

/-! # Normalization of the stabilizer average in the finite orbit space -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell.Kernels QuotientDual
open BMSZ.Theory BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Tube
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] {S : Subgroup K} [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {χ : S →* ℂ} (hc : Continuous χ)

open FineSections

variable [μ.IsMulRightInvariant]

omit [CompactSpace K] [CompactSpace S] [IsFiniteMeasure μ] in
theorem average_fixed (χ : S →* ℂ) (m : S) (x : K) (f : C(K,ℂ)) :
    average μ χ (right (m.val*x) f) = χ m * average μ χ (right x f) := by
  change (∫ s : S, f (s.val*(m.val*x)) * χ s⁻¹ ∂μ) =
    χ m * ∫ s : S, f (s.val*x) * χ s⁻¹ ∂μ
  rw [← integral_mul_right_eq_self (μ := μ) (fun s : S ↦ f (s.val*x) * χ s⁻¹) m,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only
    rw [Subgroup.coe_mul,mul_assoc,mul_inv_rev,map_mul χ,mul_left_comm (χ m),← mul_assoc (χ m),
      ← map_mul χ,mul_inv_cancel,map_one,one_mul])

variable [T2Space K] [μ.IsOpenPosMeasure]

include hc μ in
theorem point :
    ∃ f : C(K,ℂ), FiniteFunction f ∧ Covariant χ f ∧ f 1 = 1 := by
  obtain ⟨p,hp,he⟩ := finite_detect μ hc
  let L := (average μ χ p)⁻¹ • averageL μ hc
  let f : C(K,ℂ) := ⟨fun x ↦ L (right x p),
    L.continuous.comp (ContinuousMap.continuous_of_continuous_uncurry _
      (p.continuous.comp (continuous_snd.mul continuous_fst)))⟩
  refine ⟨f,⟨f.continuous,?_⟩,fun m x ↦ ?_,?_⟩
  · have hf : FineExterior.RightFinite p :=
      ⟨_,hp,fun k ↦ Submodule.subset_span (Set.mem_range_self k)⟩
    let T : C(K,ℂ) →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun x ↦ L.toLinearMap.comp (right x)
    have := orbit_finite hf
    refine ⟨(orbit p).map T,inferInstance,fun k ↦ ⟨right k p,
      Submodule.subset_span (Set.mem_range_self k),?_⟩⟩
    funext x
    change L (right x (right k p)) = L (right (x*k) p)
    congr 1
    exact ContinuousMap.ext fun a ↦ congrArg p (mul_assoc a x k)
  · change (average μ χ p)⁻¹ * average μ χ (right (m.val*x) p) =
      χ m * ((average μ χ p)⁻¹ * average μ χ (right x p))
    rw [average_fixed,mul_left_comm]
  change (average μ χ p)⁻¹ * average μ χ (right 1 p) = 1
  have h : right 1 p = p := ContinuousMap.ext fun x ↦ congrArg p (mul_one x)
  rw [h,inv_mul_cancel₀ he]

end BMSZ.Analysis.StarExact.Dilation
