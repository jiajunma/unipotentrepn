import CombUnipotent.AC.ReesMembership
import CombUnipotent.AC.ReesComparison

/-! # Power clearing and the saturation of a lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)

theorem lattice_saturation (h : ∀ x ∈ I, f x ∈ I) (hc : ∀ x, ∃ n : ℕ, (f ^ n) x ∈ I) :
  saturation f I = ⊤ := by
  apply top_unique
  intro x _hx
  exact (saturation_mem f I h x).mpr (hc x)

end BMSZ.AC.Rees
