import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Pull back an orthonormal basis from the range of an injective real linear map. -/
theorem levi_basis_pull {W E : Type} [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : W →ₗ[ℝ] E) (h : Function.Injective L) : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ W), ∀ i j, inner ℝ (L (b i)) (L (b j)) = if i = j then 1 else 0 := by
  classical
  let e := LinearEquiv.ofInjective L h
  let o := stdOrthonormalBasis ℝ ↥(LinearMap.range L)
  refine ⟨Module.finrank ℝ ↥(LinearMap.range L), o.toBasis.map e.symm, ?_⟩
  intro i j
  have hL (v : ↥(LinearMap.range L)) : L (e.symm v) = (v : E) := by
    exact congrArg (fun x : ↥(LinearMap.range L) => (x : E)) (e.apply_symm_apply v)
  simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
  rw [hL (o i), hL (o j)]
  exact orthonormal_iff_ite.mp o.orthonormal i j

end BMSZ.Theory.LeviExtension
