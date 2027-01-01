import CombUnipotent.CountingProof.HOneCosApply
import CombUnipotent.CountingProof.HOneCosIntegral
import CombUnipotent.CountingProof.HOneCosProduct
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Right translation acts on each integral slice. -/
theorem cosetSlice_right (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (v : G → ℂ) (c : C) (h : H) : cosetSlice e (ambientAction φ (1,h) v) c = doubleAction H (1,h) (cosetSlice e v c) := by
  funext x
  change ambientAction φ (1, h) v (e (c, x)) =
    doubleAction H (1, h) (cosetSlice e v c) x
  rw [ambientAction_apply, coset_integral_apply]
  simp only [inv_one, one_mul]
  change v (e (c, x) * φ h) = v (e (c, x * h))
  rw [coset_product φ e he c x h]

end BMSZ.Counting.Hecke
