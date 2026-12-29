import CombUnipotent.AC.ReesRestriction
import Mathlib.Analysis.Complex.Basic

/-! # The complex representation furnished by a group of units
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G R : Type} [Group G] [Ring R] [Algebra ℂ R]

def operators (u : G →* Rˣ) (X : ModuleCat.{0} R) :
    G →* End ℂ (underlying (algebraMap ℂ R) X) where
  toFun := linearMove u ℂ X
  map_one' := by
    apply LinearMap.ext
    intro x
    suffices ∀ y : X, (u 1 : R) • y = y from this x
    intro y
    rw [map_one,Units.val_one,one_smul]
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    suffices ∀ y : X, (u (g*k) : R) • y = (u g : R) • ((u k : R) • y) from this x
    intro y
    rw [map_mul,Units.val_mul,mul_smul]

end BMSZ.AC.Rees
