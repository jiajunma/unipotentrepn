import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module

/-! # Length after localization is additive
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (S : Submonoid B)

theorem localized_length_add {L N : Type} [AddCommGroup L] [Module B L] [AddCommGroup N] [Module B N]
  (f : L →ₗ[B] M) (g : M →ₗ[B] N) (hf : Function.Injective f) (hg : Function.Surjective g)
  (h : Function.Exact f g) :
  Module.length (Localization S) (LocalizedModule S M) =
    Module.length (Localization S) (LocalizedModule S L) +
    Module.length (Localization S) (LocalizedModule S N) := by
  apply Module.length_eq_add_of_exact (LocalizedModule.map S f) (LocalizedModule.map S g)
    (LocalizedModule.map_injective S f hf) (LocalizedModule.map_surjective S g hg)
  exact fun x ↦ LocalizedModule.map_exact S f g h x

end BMSZ.AC.Orbit
