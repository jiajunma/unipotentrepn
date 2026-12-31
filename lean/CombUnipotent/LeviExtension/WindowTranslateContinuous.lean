import CombUnipotent.LeviExtension.VectorMean

/-! # Summands are continuous by composition and products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [TopologicalSpace K] [IsTopologicalGroup K]

/-- Summands are continuous by composition and products. -/
theorem window_translate_continuous {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) [TopologicalSpace K] [IsTopologicalGroup K]
    (hb : ∀ i, Continuous (b i).val) (f : K → ℂ) (hf : Continuous f) (g : K) :
    Continuous (fun t : K ↦ ∑ i, f (t * a i) * (b i).val (t⁻¹ * g)) := by
  apply continuous_finsetSum
  intro i _
  exact (hf.comp (continuous_id.mul continuous_const)).mul
    ((hb i).comp (continuous_inv.mul continuous_const))

end BMSZ.Theory.LeviExtension.CompactBase
