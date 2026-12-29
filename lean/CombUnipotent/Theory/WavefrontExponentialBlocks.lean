import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The determinant along a preserved subspace and its quotient -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
open Module LinearMap
open scoped Classical

variable {U L W : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem det_two (f : Module.End ℝ (U × L)) (a : Module.End ℝ U)
    (b : Module.End ℝ L) (h : ∀ u, f (u,0) = (a u,0))
    (g : ∀ y, (f (0,y)).2 = b y) :
    LinearMap.det f = LinearMap.det a * LinearMap.det b := by
  let d := Module.Free.chooseBasis ℝ U
  let e := Module.Free.chooseBasis ℝ L
  have h₁ : fst ℝ U L ∘ₗ f ∘ₗ inl ℝ U L = a := by
    ext u
    simpa using congrArg Prod.fst (h u)
  have h₂ : snd ℝ U L ∘ₗ f ∘ₗ inl ℝ U L = 0 := by
    ext u
    simpa using congrArg Prod.snd (h u)
  have h₃ : snd ℝ U L ∘ₗ f ∘ₗ inr ℝ U L = b := by
    ext y
    simpa using g y
  rw [← det_toMatrix (d.prod e),toMatrix_prod_eq_fromBlocks,h₁,h₂,h₃,
    map_zero,Matrix.det_fromBlocks_zero₂₁,det_toMatrix,det_toMatrix]

end BMSZ.Theory.WavefrontRow.Incidence.Germs.ExponentialFibre
