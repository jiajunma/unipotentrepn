import CombUnipotent.LeviExtension.VectorMean

/-! # The vector mean lies in W after evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K : Type} [Group K] (W : Submodule ℂ (K → ℂ)) {n : ℕ}
    (a : Fin n → K) (b : Fin n → W) (M : Dual ℂ (K → ℂ))
    [FiniteDimensional ℂ W]

/-- The vector mean lies in W after evaluation. -/
theorem window_kernel_mean (y : K → K → ℂ) (hy : ∀ t, y t ∈ W) : (fun g ↦ M (fun t ↦ y t g)) ∈ W := by
  classical
  let z : K → W := fun t => ⟨y t, hy t⟩
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range z)) := inferInstance
  obtain ⟨ν, hν⟩ := vector_mean (H := K) W M
  have hval : (ν z).1 = fun g : K => M (fun t => y t g) := by
    funext g
    have h := hν z hfin ((LinearMap.proj g : (K → ℂ) →ₗ[ℂ] ℂ).comp W.subtype)
    simpa [z] using h
  rw [← hval]
  exact (ν z).property

end BMSZ.Theory.LeviExtension.CompactBase
