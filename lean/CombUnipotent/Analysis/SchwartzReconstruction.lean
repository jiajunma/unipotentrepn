import CombUnipotent.Analysis.SchwartzSynthesis
import CombUnipotent.Analysis.OpenCellGeometryKernelChart

/-! # Reconstruction by two ordinary integrations on a Euclidean space -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local instance schwartz_poly {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    PolynormableSpace ℂ 𝓢(X,ℂ) := (schwartz_withSeminorms ℂ X ℂ).toPolynormableSpace

theorem recover_frequency (g f : 𝓢(V,ℂ)) (x z : V) :
    (∫ ξ, amplitude g f (z,ξ) * packet g (z,ξ) x) =
      f x * (g (x-z) * g (x-z)) := by
  have he : (𝓕⁻ (𝓕 (window g f z))) x = window g f z x := by rw [fourierInv_fourier_eq]
  rw [← SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at he
  simp only [Circle.smul_def,smul_eq_mul] at he
  rw [← mul_assoc,← window_apply,← he,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [amplitude,packet_apply,OpenCell.Kernel.phase]
  ring

theorem reproduce (g f : 𝓢(V,ℂ)) (hg : (∫ x, g x * g x) = 1) :
    (packet_poly g).synthesis g f = f := by
  ext x
  obtain ⟨hi,he⟩ := (packet_poly g).applied g f (OpenCell.Kernel.point x)
  rw [Measure.volume_eq_prod] at hi he
  rw [integral_prod _ hi] at he
  refine he.trans ?_
  change (∫ z, ∫ ξ, amplitude g f (z,ξ) * packet g (z,ξ) x) = f x
  simp_rw [recover_frequency]
  rw [integral_const_mul,integral_sub_left_eq_self (fun z ↦ g z * g z),hg,mul_one]

theorem recover_linear (g f : 𝓢(V,ℂ)) (hg : (∫ x, g x * g x) = 1)
    (L : 𝓢(V,ℂ) →L[ℂ] ℂ) :
    L f = ∫ z, amplitude g f z * L (packet g z) :=
  (congrArg L (reproduce g f hg).symm).trans ((packet_poly g).applied g f L).2

end BMSZ.Analysis.Heisenberg.Kernel
