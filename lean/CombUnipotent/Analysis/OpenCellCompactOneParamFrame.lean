import CombUnipotent.Analysis.OpenCellCompactOneParamWord

/-! # An ordered product chart for any covered matrix subspace -/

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

include hc hk he in
theorem word :
    ∃ u : V → G, Extension.Product (directions T) u ∧
      HasStrictFDerivAt (T ∘ u) V.subtypeL 0 := by
  let b := Module.finBasis ℝ V
  let L := fun i ↦ (b.coord i).toContinuousLinearMap
  let g := fun i ↦ (toSpanSingleton ℝ (b i).val).comp (L i)
  obtain ⟨u,hu,hd⟩ := word_sum (N := V) T V hc hk he Finset.univ b L
  have hh : (∑ i, g i) = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hm (s : Finset (Fin (Module.finrank ℝ V))) :
        (∑ i ∈ s,g i) x = V.subtype (∑ i ∈ s,b.repr x i • b i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,map_add,ih]
        rfl
    rw [hm,b.sum_repr]
    rfl
  exact ⟨u,hu,hd.congr_fderiv hh⟩

include hk he in
theorem frame (hT : IsProperMap T) (hr : ∀ᶠ g in 𝓝 (1:G), read (T g) ∈ V) :
    ∃ u : V → G, Extension.Product (directions T) u ∧ Nonempty (Extension.MatrixFrame T u) := by
  obtain ⟨u,hu,hd⟩ := word T V hT.isClosedMap hk he
  exact ⟨u,hu,Cayley.frame V T u hT.continuous (Cayley.local_inj hk) hr hd⟩
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
