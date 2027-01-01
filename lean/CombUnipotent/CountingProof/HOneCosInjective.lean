import CombUnipotent.CountingProof.HOneCosClass
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The coset map is injective along an embedding. -/
theorem cosetMap_injective (φ : H →* G) (hφ : Function.Injective φ) : Function.Injective (cosetMap φ) := by
  rintro ⟨c, h⟩ ⟨d, k⟩ hpq
  have hcd : c = d := by
    have e := congrArg (fun g : G => (QuotientGroup.mk g : G ⧸ φ.range)) hpq
    simpa only [cosetMap_class] using e
  subst d
  have he : c.out * φ h = c.out * φ k := hpq
  have hf : φ h = φ k := mul_left_cancel he
  have hk : h = k := hφ hf
  subst k
  rfl

end BMSZ.Counting.Hecke
