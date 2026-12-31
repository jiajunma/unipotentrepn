import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The window-word range is closed under products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A K : Type} [Ring A] [Algebra ℂ A] [Group K]
    (U : Subalgebra ℂ A) (r : K →* A)

/-- The window-word range is closed under products. -/
theorem window_word_product (hc : ∀ k : K, ∀ u : U, r k * (u : A) * r k⁻¹ ∈ U) (u v : U) (k l : K) : ((u : A) * r k) * ((v : A) * r l) ∈ Set.range (fun z : U × K ↦ (z.1 : A) * r z.2) := by
  refine ⟨(u * ⟨r k * (v : A) * r k⁻¹, hc k v⟩, k * l), ?_⟩
  change ((u : A) * (r k * (v : A) * r k⁻¹)) * r (k * l) =
    ((u : A) * r k) * ((v : A) * r l)
  rw [r.map_mul k l]
  calc
    ((u : A) * (r k * (v : A) * r k⁻¹)) * (r k * r l) =
        (u : A) * r k * (v : A) * (r k⁻¹ * r k) * r l := by
          simp only [mul_assoc]
    _ = ((u : A) * r k) * ((v : A) * r l) := by
      rw [← r.map_mul (k⁻¹) k, inv_mul_cancel k, map_one r]
      simp only [mul_one, mul_assoc]

end BMSZ.Theory.LeviExtension.CompactBase
