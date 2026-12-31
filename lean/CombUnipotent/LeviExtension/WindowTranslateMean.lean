import CombUnipotent.LeviExtension.WindowTranslateContinuous
import CombUnipotent.LeviExtension.WindowTranslateEntry
import CombUnipotent.LeviExtension.VectorMean

/-! # Left translation of f agrees with the translated window expression under M -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [TopologicalSpace K] [IsTopologicalGroup K]

/-- Left translation of f agrees with the translated window expression under M. -/
theorem window_translate_mean (hb : ∀ i, Continuous (b i).val)
    (hi : ∀ z : K → ℂ, Continuous z → ∀ k : K, M (fun t ↦ z (k * t)) = M z)
    (R : Dual ℂ (K → ℂ))
    (hr : ∀ f, R f = M (fun t ↦ ∑ i, f (t * a i) * (b i).val t⁻¹))
    (f : K → ℂ) (hf : Continuous f) (g : K) :
    R (fun t ↦ f (g * t)) = M (fun t ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) := by
  rw [hr]
  have hcont : Continuous (fun t : K ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) :=
    window_translate_continuous W a b hb f hf g
  have hM := hi _ hcont g
  calc
    M (fun t ↦ ∑ i, f (g * (t * a i)) * (b i).val t⁻¹) =
        M (fun t ↦ ∑ i, f ((g * t) * a i) * (b i).val ((g * t)⁻¹ * g)) := by
          apply congrArg (fun z : K → ℂ ↦ M z)
          funext t
          simp [mul_inv, mul_assoc]
    _ = M (fun t ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) := by
          simpa using hM

end BMSZ.Theory.LeviExtension.CompactBase
