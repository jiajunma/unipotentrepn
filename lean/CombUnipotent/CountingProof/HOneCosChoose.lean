import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- A group element realizing a prescribed source and target. -/
theorem coset_left_choice (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (a c : C) (p : H) : (e (a,1) * φ p * (e (c,1))⁻¹)⁻¹ * e (a,1) = e (c,p⁻¹) := by
  rw [he c p⁻¹]
  simp only [mul_inv_rev, inv_inv, map_inv, mul_assoc, inv_mul_cancel, mul_one]

end BMSZ.Counting.Hecke
