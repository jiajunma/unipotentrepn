import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Lifting the inverse on graph fibres -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Extend an additive map satisfying the scalar evaluation rule to the tensor product. -/
theorem graph_balanced_extension {A K M V : Type*} [CommRing A] [Field K] [Algebra A K] [AddCommGroup M] [Module A M]
    [AddCommGroup V] [Module K V] (g : M → V)
    (hg : ∀ x y, g (x+y) = g x + g y)
    (hs : ∀ (a : A) (x : M), g (a • x) = algebraMap A K a • g x) :
  ∃ G : K ⊗[A] M →ₗ[K] V, ∀ (c : K) (x : M), G (c ⊗ₜ[A] x) = c • g x := by
  letI : Module A V := Module.compHom V (algebraMap A K)
  letI : IsScalarTower A K V := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let l : M →ₗ[A] V :=
    { toFun := g
      map_add' := hg
      map_smul' := fun a x ↦ hs a x }
  exact ⟨LinearMap.liftBaseChange K l, fun c x ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
