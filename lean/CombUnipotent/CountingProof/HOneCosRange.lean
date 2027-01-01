import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The residual factor belongs to the integral image. -/
theorem cosetMap_remainder (φ : H →* G) (x : G) : (Quotient.out (QuotientGroup.mk x : G ⧸ φ.range))⁻¹ * x ∈ φ.range := by
  apply (QuotientGroup.eq (s := φ.range)).mp
  exact QuotientGroup.out_eq (QuotientGroup.mk x : G ⧸ φ.range)

end BMSZ.Counting.Hecke
