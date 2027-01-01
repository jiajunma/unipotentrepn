import CombUnipotent.CountingProof.HOneCosRange
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Every element has coset coordinates. -/
theorem cosetMap_surjective (φ : H →* G) : Function.Surjective (cosetMap φ) := by
  intro x
  let c : G ⧸ φ.range := QuotientGroup.mk x
  have hr : c.out⁻¹ * x ∈ φ.range := cosetMap_remainder φ x
  obtain ⟨h, hh⟩ := hr
  refine ⟨(c, h), ?_⟩
  change c.out * φ h = x
  rw [hh, mul_inv_cancel_left]

end BMSZ.Counting.Hecke
