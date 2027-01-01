import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The right integral factor acts within one coset. -/
theorem coset_product (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (c : C) (x h : H) : e (c,x) * φ h = e (c,x*h) := by
  rw [he c x, he c (x * h), map_mul, mul_assoc]

end BMSZ.Counting.Hecke
