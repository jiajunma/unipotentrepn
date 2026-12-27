import CombUnipotent.Analysis.PositiveCompletion
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # The product of two coefficient families as a single unitary coefficient -/

noncomputable section
namespace BMSZ.Analysis.Positive
open scoped InnerProductSpace ComplexConjugate

namespace HilbertTensor
open UniformSpace TensorProduct
open scoped TensorProduct

variable {G P Q : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  (π : Action G P) (τ : Action G Q)

abbrev Space (P Q : Type*) [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] := Completion (P ⊗[ℂ] Q)

def includeVector (x : P) (y : Q) : Space P Q := Completion.toComplₗᵢ (𝕜 := ℂ) (x ⊗ₜ[ℂ] y)

def tensor (g : G) := TensorProduct.congrIsometry (π g) (τ g)

omit [TopologicalSpace G] in
theorem apply (g : G) (x : P) (y : Q) :
    tensor π τ g (x ⊗ₜ[ℂ] y) = (π g x) ⊗ₜ[ℂ] (τ g y) := rfl

omit [TopologicalSpace G] in
theorem one (z : P ⊗[ℂ] Q) : tensor π τ 1 z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [apply,map_one,map_one]; rfl
  | add x y hx hy => rw [map_add,hx,hy]

omit [TopologicalSpace G] in
theorem mul (g h : G) (z : P ⊗[ℂ] Q) :
    tensor π τ (g*h) z = tensor π τ g (tensor π τ h z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [apply,map_mul,map_mul,apply,apply]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

variable (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)

include hπ hτ in
theorem cont (z : P ⊗[ℂ] Q) : Continuous fun g ↦ tensor π τ g z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul x y =>
    exact ((TensorProduct.mkL ℂ P Q).continuous.comp (hπ x)).clm_apply (hτ y)

def bridge (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z) :
    Bridge G (P ⊗[ℂ] Q) (Space P Q) where
  embed := Completion.toComplₗᵢ.toLinearMap
  dense := Completion.denseRange_coe
  op g := (tensor π τ g).toLinearEquiv
  one := one π τ
  mul := mul π τ
  norm g z := (Completion.norm_coe _).trans (((tensor π τ g).norm_map z).trans (Completion.norm_coe _).symm)
  cont z := Completion.toComplₗᵢ.continuous.comp (cont π τ hπ hτ z)

theorem coefficient (x x' : P) (y y' : Q) (g : G) :
    coeff (bridge π τ hπ hτ).act (includeVector x y) (includeVector x' y') g =
    coeff π x x' g * coeff τ y y' g := by
  refine ((bridge π τ hπ hτ).coefficient (x ⊗ₜ[ℂ] y) (x' ⊗ₜ[ℂ] y') g).trans ?_
  exact (Completion.inner_coe (𝕜 := ℂ) (x ⊗ₜ[ℂ] y) ((π g x') ⊗ₜ[ℂ] (τ g y'))).trans
    (TensorProduct.inner_tmul ℂ x (π g x') y (τ g y'))

end HilbertTensor
end BMSZ.Analysis.Positive
