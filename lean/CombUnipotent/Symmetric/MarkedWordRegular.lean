import CombUnipotent.Symmetric.MarkedWordTensors

/-! # Regular coefficients on the full complex linear group in Counting (6.9) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame
open scoped TensorProduct

variable {V U W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- Evaluate matrix entries of the automorphism or its inverse, allowing
arbitrary test vectors and linear forms. -/
def matrixGenerators (V : Type) [AddCommGroup V] [Module ℂ V] :
    Set ((V ≃ₗ[ℂ] V) → ℂ) :=
  {f | ∃ (x : V) (L : Dual ℂ V),
    f = (fun g ↦ L (g x)) ∨ f = (fun g ↦ L (g⁻¹ x))}

def matrixAlgebra (V : Type) [AddCommGroup V] [Module ℂ V] :
    Subalgebra ℂ ((V ≃ₗ[ℂ] V) → ℂ) :=
  Algebra.adjoin ℂ (matrixGenerators V)

def regularCoefficients (ρ : Representation ℂ (V ≃ₗ[ℂ] V) U) : Prop :=
  ∀ v (L : Dual ℂ U), (fun g ↦ L (ρ g v)) ∈ matrixAlgebra V

def definingAction (V : Type) [AddCommGroup V] [Module ℂ V] :
    Representation ℂ (V ≃ₗ[ℂ] V) V where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

theorem defining_apply (g : V ≃ₗ[ℂ] V) (v : V) : definingAction V g v = g v := rfl

theorem defining_regular (V : Type) [AddCommGroup V] [Module ℂ V] :
    regularCoefficients (definingAction V) :=
  fun v L ↦ Algebra.subset_adjoin (show _ ∈ matrixGenerators V from ⟨v, L, Or.inl rfl⟩)

theorem dual_regular (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    regularCoefficients (definingAction V).dual := by
  intro v L
  obtain ⟨x, h⟩ := dual_coefficient (definingAction V) defining_apply v L
  exact Algebra.subset_adjoin (show _ ∈ matrixGenerators V from ⟨x, v, Or.inr h⟩)

theorem tensor_regular {I : Type} [Fintype I] (b : Basis I ℂ U)
    (ρ : Representation ℂ (V ≃ₗ[ℂ] V) U) (σ : Representation ℂ (V ≃ₗ[ℂ] V) W)
    (hρ : regularCoefficients ρ) (hσ : regularCoefficients σ) :
    regularCoefficients (ρ.tprod σ) := by
  intro t L
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have he : (fun g ↦ L ((ρ.tprod σ) g (x ⊗ₜ[ℂ] y))) =
        (fun g ↦ ∑ i, b.repr (ρ g x) i * L (b i ⊗ₜ[ℂ] σ g y)) := by
      funext g
      rw [Representation.tprod_apply, TensorProduct.map_tmul, tensor_coefficient_sum b]
    rw [he]
    exact products_sum_mem (matrixAlgebra V)
      (fun i g ↦ b.repr (ρ g x) i) (fun i g ↦ L (b i ⊗ₜ[ℂ] σ g y))
      (fun i ↦ hρ x (b.coord i)) (fun i ↦ hσ y (L.comp (TensorProduct.mk ℂ U W (b i))))
  | add t u ht hu =>
    have he : (fun g ↦ L ((ρ.tprod σ) g (t + u))) =
        (fun g ↦ L ((ρ.tprod σ) g t)) + (fun g ↦ L ((ρ.tprod σ) g u)) := by
      funext g
      simp only [map_add, Pi.add_apply]
    rw [he]
    exact (matrixAlgebra V).add_mem ht hu

end BMSZ.Counting.Symmetric.Marked.Cartan
