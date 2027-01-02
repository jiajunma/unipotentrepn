import CombUnipotent.Howe.TraceCoadjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Group.Constructions

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A single scaled derivative transforms by the real adjoint coefficients under the embedding. -/
theorem frequency_domain_translate (S : ClassicalGroup) (a : Module.Basis ι ℝ (real S.space)) (U : S.G →* (V ≃ₗᵢ[ℂ] V)) (T : S.G →* (W ≃ₗᵢ[ℂ] W)) (J : W →ₗᵢ[ℂ] V) (hj : ∀ g x, J (T g x) = U g (J x)) (D : ι → W →ₗ[ℂ] W) (ht : ∀ g j x, D j (T g x) = T g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • D i x)) (x : W) (b : ℂ) (g : S.G) (j : ι) : J (b • D j (T g x)) = U g (∑ i, (a.repr (adjointOp S.matrix (S.native.cover.proj g)⁻¹ (a j)) i : ℂ) • J (b • D i x)) := by
  rw [ht g j x, ← map_smul, hj]
  apply congrArg (U g)
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm b, map_smul]

end BMSZ.Theory.Paper.JAMS
