import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module

/-! # Length is invariant under a localized isomorphism
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

theorem localized_length_iso {B M N : Type} [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup N]
  [Module B N] (S : Submonoid B) (e : M ≃ₗ[B] N) :
  Module.length (Localization S) (LocalizedModule S M) =
    Module.length (Localization S) (LocalizedModule S N) := by
  exact LinearEquiv.length_eq (LinearEquiv.ofBijective
    (LocalizedModule.map S e.toLinearMap)
    ⟨LocalizedModule.map_injective S e.toLinearMap e.injective,
      LocalizedModule.map_surjective S e.toLinearMap e.surjective⟩)

end BMSZ.AC.Orbit
