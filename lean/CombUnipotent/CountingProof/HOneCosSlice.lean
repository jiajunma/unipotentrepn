import CombUnipotent.CountingProof.HOneCosApply
import CombUnipotent.CountingProof.HOneCosIntegral
import CombUnipotent.CountingProof.HOneCosMove
import CombUnipotent.CountingProof.HeckeCosetModel

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The action in a translated slice is the integral action. -/
theorem cosetSlice_action (φ : H →* G) (e : C × H ≃ G) (he : ∀ c x, e (c,x) = e (c,1) * φ x) (g : G) (h : H) (a c : C) (k : H) (hk : g⁻¹ * e (a,1) = e (c,k)) (v : G → ℂ) : cosetSlice e (ambientAction φ (g,h) v) a = doubleAction H (k⁻¹,h) (cosetSlice e v c) := by
  funext x
  change ambientAction φ (g, h) v (e (a, x)) =
    doubleAction H (k⁻¹, h) (cosetSlice e v c) x
  rw [ambientAction_apply, coset_integral_apply]
  change v (g⁻¹ * e (a, x) * φ h) =
    v (e (c, (k⁻¹)⁻¹ * x * h))
  rw [inv_inv, coset_move φ e he g h a c k hk x]

end BMSZ.Counting.Hecke
