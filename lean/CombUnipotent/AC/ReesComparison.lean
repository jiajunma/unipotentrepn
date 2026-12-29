import CombUnipotent.AC.ReesKernel
import CombUnipotent.AC.ReesLayer

/-! # Comparison of two layers from common representatives
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem same_layer {D : Type} [AddCommGroup D] [Module R D]
    {U V W X : Submodule R M} (p : D →ₗ[R] V) (q : D →ₗ[R] X)
    (hp : ∀ x ∈ V, ∃ y, x - (p y).val ∈ U) (hq : ∀ x ∈ X, ∃ y, x - (q y).val ∈ W)
    (he : ∀ y, (p y).val ∈ U ↔ (q y).val ∈ W) :
    Nonempty (layer U V ≃ₗ[R] layer W X) := by
  apply quotient_iso _ _ (onto_layer U V p hp) (onto_layer W X q hq)
  intro y
  change (U.comap V.subtype).mkQ (p y) = 0 ↔ (W.comap X.subtype).mkQ (q y) = 0
  rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact he y

end BMSZ.AC.Rees
