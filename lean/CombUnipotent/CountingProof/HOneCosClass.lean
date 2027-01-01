import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Taking the coset recovers the first coordinate. -/
theorem cosetMap_class (φ : H →* G) (p : (G ⧸ φ.range) × H) :
    (QuotientGroup.mk (cosetMap φ p) : G ⧸ φ.range) = p.1 := by
  change (↑(p.1.out * φ p.2) : G ⧸ φ.range) = p.1
  rw [QuotientGroup.mk_mul_of_mem (s := φ.range) _ (show φ p.2 ∈ φ.range from ⟨p.2, rfl⟩)]
  exact QuotientGroup.out_eq p.1

end BMSZ.Counting.Hecke
