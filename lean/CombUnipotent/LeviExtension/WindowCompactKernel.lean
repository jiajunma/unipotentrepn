import CombUnipotent.LeviExtension.WindowSampleBasis
import CombUnipotent.LeviExtension.WindowKernelIdentity
import CombUnipotent.LeviExtension.WindowKernelLinear
import CombUnipotent.LeviExtension.WindowTranslateMean
import CombUnipotent.LeviExtension.WindowKernelImage

/-! # Construct a common projection functional on a finite translation invariant space of compact coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
    (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct a common projection functional on a finite translation invariant space of compact coefficients. -/
theorem window_compact_kernel
    (hw : ∀ h : K, ∀ f ∈ W, (fun g ↦ f (h * g)) ∈ W)
    (hc : ∀ f ∈ W, Continuous f) :
    ∃ R : Dual ℂ (K → ℂ),
      (∀ f ∈ W, R f = f 1) ∧
      ∀ f : K → ℂ, Continuous f → (fun g ↦ R (fun t ↦ f (g * t))) ∈ W := by
  obtain ⟨n, a, b, hs⟩ := window_sample_basis W
  obtain ⟨M, hm, hM⟩ := compact_mean (MonoidHom.id K)
  have hi : ∀ z : K → ℂ, Continuous z → ∀ k : K,
      M (fun t ↦ z (k * t)) = M z := by
    intro z hz k
    simpa using hM z (by simpa using hz) k
  obtain ⟨R, hr⟩ := window_kernel_linear W a b M
  have hb : ∀ i, Continuous (b i).val := by
    intro i
    exact hc (b i).val (b i).2
  refine ⟨R, ?_, ?_⟩
  · intro f hf
    exact window_kernel_identity W a b M hw hs hm R hr f hf
  · intro f hf
    have hEq :
        (fun g ↦ R (fun t ↦ f (g * t))) =
          (fun g ↦ M (fun t ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g))) := by
      funext g
      exact window_translate_mean W a b M hb hi R hr f hf g
    rw [hEq]
    exact window_kernel_image W a b M hw f

end BMSZ.Theory.LeviExtension.CompactBase
