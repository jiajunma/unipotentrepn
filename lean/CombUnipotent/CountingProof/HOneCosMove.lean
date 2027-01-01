import CombUnipotent.CountingProof.HOneCosProduct
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Transport an argument into its source coset. -/
theorem coset_move (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (g : G) (h : H) (a c : C) (k : H) (hk : g⁻¹ * e (a,1) = e (c,k)) (x : H) : g⁻¹ * e (a,x) * φ h = e (c,k*x*h) := by
  rw [he a x]
  simp only [← mul_assoc, hk]
  rw [coset_product φ e he c k x, coset_product φ e he c (k * x) h]

end BMSZ.Counting.Hecke
