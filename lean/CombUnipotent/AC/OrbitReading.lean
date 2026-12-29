import CombUnipotent.AC.ReesKernel
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Additive readings on modules supported away from an open orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G]

/-- A function on modules that has the same value on linearly isomorphic objects.
The ring may include operators for the full compact action. -/
def respectsIso (v : ModuleCat.{0} R → G) : Prop :=
  ∀ {X Y : ModuleCat.{0} R}, (X ≃ₗ[R] Y) → v X = v Y

/-- Additivity for submodules of objects in the specified class. In the open
orbit argument these are the objects supported on the closed complement. -/
def additive (S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G) : Prop :=
  respectsIso v ∧ ∀ X : ModuleCat.{0} R, S X → ∀ U : Submodule R X,
    v X = v (ModuleCat.of R U) + v (ModuleCat.of R (X ⧸ U))

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The index in the order target minus source. Only the kernel and cokernel
need be supported on the closed complement for it to be used there. -/
def index (v : ModuleCat.{0} R → G) (f : M →ₗ[R] N) : G :=
  v (ModuleCat.of R (N ⧸ f.range)) - v (ModuleCat.of R f.ker)

/-- An isomorphism off the specified closed complement. -/
def away (S : ModuleCat.{0} R → Prop) (f : M →ₗ[R] N) : Prop :=
  S (ModuleCat.of R f.ker) ∧ S (ModuleCat.of R (N ⧸ f.range))

end BMSZ.AC.Orbit
