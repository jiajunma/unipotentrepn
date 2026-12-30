import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Mutual inverses on a graph quotient -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The two formulas on elementary tensors suffice for both inverse identities. -/
theorem graph_tensor_inverses {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    {M : Type*} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Algebra A K] [IsScalarTower R A K]
    (L : Submodule K (K ⊗[R] M))
    (F : ((K ⊗[R] M) ⧸ L) →ₗ[K] K ⊗[A] M)
    (G : K ⊗[A] M →ₗ[K] ((K ⊗[R] M) ⧸ L))
    (hf : ∀ (c : K) (x : M), F (L.mkQ (c ⊗ₜ[R] x)) = c ⊗ₜ[A] x)
    (hg : ∀ (c : K) (x : M), G (c ⊗ₜ[A] x) = L.mkQ (c ⊗ₜ[R] x)) :
  F.comp G = LinearMap.id ∧ G.comp F = LinearMap.id := by
  constructor
  · apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    rw [LinearMap.comp_apply, hg, hf, LinearMap.id_apply]
  · apply LinearMap.ext
    intro q
    obtain ⟨w, rfl⟩ := L.mkQ_surjective q
    change G (F (L.mkQ w)) = L.mkQ w
    induction w using TensorProduct.inductionOn with
    | tmul c x =>
        rw [hf, hg]
    | add x y hx hy =>
        simp only [map_add, hx, hy]

end BMSZ.Orbit.Eigenflag
