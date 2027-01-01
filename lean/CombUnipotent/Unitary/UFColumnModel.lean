import CombUnipotent.Unitary.UFActionTest
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical ComplexConjugate InnerProductSpace

variable {K I J Z V H Y : Type} [Group K] [TopologicalSpace K]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex linear row used in the finite matrix test. -/
def matrixRow [Fintype I] (a : I → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i : I, a i • (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ)

/-- A finite matrix family acting on columns. -/
def matrixColumnAction [Fintype I] (T : K → Matrix I I ℂ) (k : K) :
    Module.End ℂ (I → ℂ) := (T k).mulVecLin

/-- Translates of operators in the fixed-space construction of F1. -/
def columnConjugation (r : K →* Module.End ℂ V) (τ : K →* Module.End ℂ Z)
    (k : K) (A : Z →ₗ[ℂ] V) : Z →ₗ[ℂ] V :=
  (r k).comp (A.comp (τ k⁻¹))

/-- A rank-at-most-one map with fixed functional. -/
def columnTensor (ℓ : Z →ₗ[ℂ] ℂ) (w : V) : Z →ₗ[ℂ] V :=
  ℓ.smulRight w

end BMSZ.Theory.Paper.JAMS
