import CombUnipotent.AC.ReesFilteredCorrection
import CombUnipotent.AC.ReesCoordinateExtension
import CombUnipotent.AC.ReesZeroExtension

/-! # Deriving both coordinate and support conditions from the unsaturated fibre
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (hs : Function.Surjective σ)
    (s t : End A M) (h : Commute s t) [IsNoetherian A M]

theorem top_layer (U : Submodule A M) : Nonempty ((M ⧸ U) ≃ₗ[A] layer U ⊤) := by
  let e : M ≃ₗ[A] (⊤ : Submodule A M) := Submodule.topEquiv.symm
  let V : Submodule A M := ⊤
  refine quotient_iso U.mkQ ((U.comap V.subtype).mkQ.comp e.toLinearMap)
    U.mkQ_surjective ((U.comap V.subtype).mkQ_surjective.comp e.surjective) ?_
  intro x
  change U.mkQ x = 0 ↔ (U.comap V.subtype).mkQ (e x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] [Algebra k R] [IsNoetherianRing B]
    (ι : B →ₐ[k] R) {Z : Set (B →ₐ[k] k)}

include h in
theorem common_from_fibre (hi : Function.Injective s)
    (hk : ∀ a : A, σ a = 0 → ∃ b c : A, ∀ x : M, a • x = b • s x + c • t x)
    (hc : overZero σ hs (onSet ι Z) (ModuleCat.of A (M ⧸ (s.range ⊔ t.range)))) :
    common s t (overZero σ hs (onSet ι Z)) := by
  have hd := onSet_parts ι Z
  have hp := over_zero_parts σ hs hd
  obtain ⟨e⟩ := top_layer (s.range ⊔ t.range)
  exact recover_correction s t h hi (killed_parts σ) hp
    (zero_extensions σ hs hd (on_set_extensions ι Z))
    (fun X _ ↦ zero_small σ hs (onSet_zero ι Z) X)
    (killed_common σ s t h hk).2 (iso_member hp e hc)

end BMSZ.AC.Rees
