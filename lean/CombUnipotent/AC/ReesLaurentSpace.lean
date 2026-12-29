import CombUnipotent.AC.ReesLaurentRaise
import CombUnipotent.AC.ReesLaurentCutoff

/-! # The degree spaces of a bounded Laurent lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℂ X] (J : Submodule ℂ (ℤ → X))

def laurentSpace (n : ℤ) : Submodule ℂ X where
  carrier := {x | (fun i : ℤ ↦ if i = n then x else 0) ∈ J}
  zero_mem' := by simp; exact J.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i : ℤ ↦ if i = n then x+y else 0) ∈ J
    have h := J.add_mem (show (fun i : ℤ ↦ if i = n then x else 0) ∈ J from hx)
      (show (fun i : ℤ ↦ if i = n then y else 0) ∈ J from hy)
    convert h using 1
    funext i
    simp [ite_add_ite]
  smul_mem' := by
    intro r x hx
    change (fun i : ℤ ↦ if i = n then r • x else 0) ∈ J
    have h := J.smul_mem r (show (fun i : ℤ ↦ if i = n then x else 0) ∈ J from hx)
    convert h using 1
    funext i
    simp [smul_ite]

theorem laurent_start (b : ℤ) (hb : ∀ z ∈ J, ∀ i ≤ b, z i = 0) :
    laurentSpace J b = ⊥ := by
  apply bot_unique
  intro x hx
  exact (Submodule.mem_bot ℂ).mpr (laurent_cutoff J b hb b x hx le_rfl)

end BMSZ.AC.Rees
