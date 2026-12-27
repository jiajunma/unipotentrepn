import CombUnipotent.Analysis.OpenCellCompactTenIncrease

/-! # Triviality of the quaternionic diagonal character for the linear group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} (E : D.Paper V) (hJ : E.s = -1)
  {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

include hJ in
theorem all [FiniteDimensional ℂ V] (p : P) : S.scalar ψ (S.A p) := by
  by_cases h : ∀ x, E.complexBlock (S.A p) x = x
  · have ha : S.A p = D.eye := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro u
      obtain ⟨x,rfl⟩ := E.e.surjective u
      have he := congrArg E.e (h x)
      rwa [E.block_apply,E.e.apply_symm_apply] at he
    rw [ha]
    exact (S.scalar_near ψ E.central).self_of_nhds
  push Not at h
  obtain ⟨x,hx⟩ := h
  obtain ⟨t,ht,hs⟩ := increase E hJ S ψ p hx
  have he := S.scalar_mul ψ ht (all (t⁻¹*p))
  rwa [← S.A_mul,mul_inv_cancel_left] at he
termination_by Module.finrank ℂ V - Module.finrank ℂ (fixed E (S.A p))
decreasing_by
  have h₁ := Submodule.finrank_lt_finrank_of_lt hs
  have h₂ := (fixed E (S.A (t⁻¹*p))).finrank_le
  omega

include hJ in
theorem trivial (hk : ∀ t, S.T t = 1 → ψ t = 1) (p : P) (hd : |(S.top p).det| = 1) :
    ψ p = 1 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  exact S.scalar_trivial ψ hk p hd (all E hJ S (ψ.prod S.absDet) p)

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
