import CombUnipotent.AC.ReesMembership
import CombUnipotent.AC.ReesComparison

/-! # Saturation for a torsion-free quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)

theorem saturation_exact (h : ∀ x ∈ I, f x ∈ I) (hc : ∀ x, f x ∈ I → x ∈ I) :
  saturation f I = I := by
  ext x
  rw [saturation_mem f I h x]
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hn
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply] at hn
      exact ih (hc _ hn)
  · intro hx
    exact ⟨0, by simpa only [pow_zero, Module.End.one_apply] using hx⟩

end BMSZ.AC.Rees
