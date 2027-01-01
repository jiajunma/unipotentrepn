import CombUnipotent.CountingProof.HOneCosInjective
import CombUnipotent.CountingProof.HOneCosOnto
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The ambient group is parametrized by all cosets and integral indices. -/
theorem cosetMap_bijective (φ : H →* G) (hφ : Function.Injective φ) : Function.Bijective (cosetMap φ) := by
  exact ⟨cosetMap_injective φ hφ, cosetMap_surjective φ⟩

end BMSZ.Counting.Hecke
