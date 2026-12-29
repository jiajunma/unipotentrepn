import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module

/-! # Additivity for finite local lengths
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (S : Submonoid B)

theorem localized_length_nat {L N : Type} [AddCommGroup L] [Module B L] [AddCommGroup N] [Module B N]
  (hl : IsFiniteLength (Localization S) (LocalizedModule S L))
  (hn : IsFiniteLength (Localization S) (LocalizedModule S N))
  (h : Module.length (Localization S) (LocalizedModule S M) =
    Module.length (Localization S) (LocalizedModule S L) +
    Module.length (Localization S) (LocalizedModule S N)) :
  (Module.length (Localization S) (LocalizedModule S M)).toNat =
    (Module.length (Localization S) (LocalizedModule S L)).toNat +
    (Module.length (Localization S) (LocalizedModule S N)).toNat := by
  rw [h, ENat.toNat_add (Module.length_ne_top_iff.mpr hl) (Module.length_ne_top_iff.mpr hn)]

end BMSZ.AC.Orbit
