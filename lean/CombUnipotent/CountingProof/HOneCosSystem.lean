import CombUnipotent.CountingProof.HOneCosUnique
import CombUnipotent.CountingProof.HOneCosRepresentative
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Left coset coordinates exist without normality. -/
theorem cosetMap_coordinates (φ : H →* G) (hφ : Function.Injective φ) : ∃ e : (G ⧸ φ.range) × H ≃ G, ∀ c x, e (c,x) = e (c,1) * φ x := by
  refine ⟨Equiv.ofBijective (cosetMap φ) (cosetMap_bijective φ hφ), ?_⟩
  intro c x
  exact cosetMap_representative φ c x

end BMSZ.Counting.Hecke
