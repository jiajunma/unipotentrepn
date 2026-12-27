import CombUnipotent.Analysis.OpenCellCompactQuadraticKernel

/-! # The quadratic restriction of Siegel characters -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : D.Paper V)

theorem scalar_trivial (hk : ∀ t, S.T t = 1 → ψ t = 1) (p : P)
    (hd : |(S.top p).det| = 1) (h : S.scalar (ψ.prod S.absDet) (S.A p)) :
    ψ p = 1 := by
  obtain ⟨q,hA,hq⟩ := S.scalar_exact ψ h hd
  have hx := S.shear_trivial ψ hk _ (S.A_same hA)
  calc
    ψ p = ψ (p*q⁻¹*q) := by rw [inv_mul_cancel_right]
    _ = 1 := by rw [map_mul,hx,hq,one_mul]

include E in
theorem quadratic (hk : ∀ t, S.T t = 1 → ψ t = 1)
    (p : P) (hd : |(S.top p).det| = 1) : ψ p ^ 2 = 1 := by
  change S.absDet p = 1 at hd
  rw [sq,← map_mul]
  apply S.scalar_trivial ψ hk
  · change S.absDet (p*p) = 1
    rw [map_mul,hd,one_mul]
  · rw [S.A_mul]
    exact S.scalar_square _ E _ (S.topUnit p).isUnit

include E in
theorem component (hk : ∀ t, S.T t = 1 → ψ t = 1)
    {C : Type*} [TopologicalSpace C] [PreconnectedSpace C] [One C]
    (g : C → P) (h1 : g 1 = 1) (h : Continuous (S.A ∘ g))
    (c : C) (hd : |(S.top (g c)).det| = 1) : ψ (g c) = 1 := by
  apply S.scalar_trivial ψ hk _ hd
  exact S.scalar_connected _ E.central _ h (fun z ↦ (S.topUnit (g z)).isUnit)
    1 (by rw [Function.comp_apply,h1,S.A_one]) c
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
