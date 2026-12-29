import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Localization.Module

/-! # Zero length at a multiplicative set
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (S : Submonoid B)

theorem localized_length_zero (h : IsFiniteLength (Localization S) (LocalizedModule S M)) :
  (Module.length (Localization S) (LocalizedModule S M)).toNat = 0 ↔
    ∀ m : M, ∃ b ∈ S, b • m = 0 := by
  simp only [ENat.toNat_eq_zero, or_iff_left (Module.length_ne_top_iff.mpr h),
    Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]

end BMSZ.AC.Orbit
