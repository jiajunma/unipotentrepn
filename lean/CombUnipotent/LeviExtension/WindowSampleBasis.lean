import CombUnipotent.LeviExtension.WindowSampleDual
import CombUnipotent.LeviExtension.WindowSampleValue
import CombUnipotent.LeviExtension.WindowSampleEntry
import CombUnipotent.LeviExtension.VectorMean

/-! # Dual sampling gives the required value-sampling family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} (W : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ W]

/-- Dual sampling gives the required value-sampling family. -/
theorem window_sample_basis : ∃ (n : ℕ) (a : Fin n → K) (b : Fin n → W), ∀ (f : K → ℂ), f ∈ W → ∀ g : K, f g = ∑ i, f (a i) * (b i).val g := by
  let ev : K → Dual ℂ W := fun g =>
    ((LinearMap.proj g : (K → ℂ) →ₗ[ℂ] ℂ).comp W.subtype)
  obtain ⟨n, a, l, hsamp⟩ := window_sample_dual (W := W) ev
  choose b hb using (fun i : Fin n => window_sample_value (W := W) (l i))
  refine ⟨n, a, b, ?_⟩
  intro f hf g
  let v : W := ⟨f, hf⟩
  have hev (g' : K) : ev g' v = f g' := by
    simp [ev, v]
  have hb' (i : Fin n) (g' : K) : l i (ev g') = (b i).val g' := by
    exact hb i g'
  have h := window_sample_entry (W := W) ev n a l hsamp v g
  calc
    f g = ev g v := (hev g).symm
    _ = ∑ i, ev (a i) v * l i (ev g) := h
    _ = ∑ i, f (a i) * (b i).val g := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hev (a i), hb' i g]

end BMSZ.Theory.LeviExtension.CompactBase
