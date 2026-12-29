import CombUnipotent.AC.ReesAxis

/-! # Stability of the parameter torsion
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem saturation_stable (h : ∀ x ∈ I, f x ∈ I) :
  saturation f I ≤ (saturation f I).comap f := by
  conv_lhs => unfold saturation
  refine iSup_le fun n => ?_
  intro x hx
  change f x ∈ saturation f I
  refine (le_iSup (fun n : ℕ => I.comap (f ^ n)) n) ?_
  change (f ^ n) (f x) ∈ I
  have hx' : (f ^ n) x ∈ I := hx
  have hpow : (f ^ n) (f x) = f ((f ^ n) x) := by
    change (f ^ n * f) x = (f * f ^ n) x
    rw [← pow_succ, pow_succ']
  rw [hpow]
  exact h _ hx'

end BMSZ.AC.Rees
