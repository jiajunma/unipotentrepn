import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The unit coordinate selects the representative. -/
theorem cosetMap_representative (φ : H →* G) (c : G ⧸ φ.range) (x : H) : cosetMap φ (c,x) = cosetMap φ (c,1) * φ x := by simp only [cosetMap, map_one, mul_one]

end BMSZ.Counting.Hecke
