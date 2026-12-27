import CombUnipotent.Analysis.OpenCellCompactOneParamExponential

/-! # A finite word with identity derivative in the tangent coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
open Cayley ContinuousLinearMap NormedSpace
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (a : I → W →ₗ[ℝ] W)
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  (T : G →* (W →L[ℝ] W)) (V : Submodule ℝ (W →L[ℝ] W))
  (hc : IsClosedMap T) (hk : {g | T g = 1}.Finite)
  (he : ∀ X ∈ V, ∀ t : ℝ, exp (t • X) ∈ Set.range T)

def directions := {d : ℝ → G | Direction d ∧
  ∃ X : W →L[ℝ] W, ∀ t, T (d t) = exp (t • X)}

omit [IsTopologicalGroup G] [T1Space G] in
theorem matrix_smooth {d} (h : d ∈ directions T) : ContDiff ℝ ∞ (T ∘ d) := by
  have := FiniteDimensional.completeSpace ℝ W
  obtain ⟨_,X,hx⟩ := h
  have he : T ∘ d = NormedSpace.exp ∘ toSpanSingleton ℝ X := funext hx
  rw [he]
  have ha : ContDiff ℝ ∞ (exp (𝔸 := W →L[ℝ] W)) :=
    (show AnalyticOnNhd ℝ exp Set.univ from fun _ _ ↦ exp_analytic _).contDiff
  exact ha.comp (toSpanSingleton ℝ X).contDiff

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

include hc hk he in
theorem word_sum {ι : Type*} (s : Finset ι) (v : ι → V) (L : ι → N →L[ℝ] ℝ) :
    ∃ u : N → G, Extension.Product (directions T) u ∧
      HasStrictFDerivAt (T ∘ u) (∑ i ∈ s,(toSpanSingleton ℝ (v i).val).comp (L i)) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1,Extension.Product.unit,?_⟩
    rw [Finset.sum_empty]
    exact hasStrictFDerivAt_const _ _
  | insert i s hi ih =>
    obtain ⟨u,hu,hdu⟩ := ih
    obtain ⟨d,hd,he'⟩ := direction T V hc hk he (v i)
    refine ⟨fun z ↦ u z*d (L i z),hu.step hd ⟨hd,_,he'⟩ (L i),?_⟩
    rw [Finset.sum_insert hi,add_comm]
    have hm : T ∘ (fun z ↦ u z*d (L i z)) = (T ∘ u)*(fun z ↦ T (d (L i z))) :=
      funext fun _ ↦ map_mul _ _ _
    rw [hm]
    refine Diagonal.Forms.clm_product (N := N) (W := W) _ _ _ _ hdu
      (direction_derivative T he' (L i)) ?_ ?_
    · rw [Function.comp_apply,hu.zero,map_one]
    · simp [hd.zero]
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
