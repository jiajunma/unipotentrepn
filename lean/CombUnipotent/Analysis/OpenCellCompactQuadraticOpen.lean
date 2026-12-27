import CombUnipotent.Analysis.OpenCellCompactQuadraticRays

/-! # A local surjectivity criterion for products of straight lines -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open ContinuousLinearMap
namespace Siegel
namespace Rays
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : F) (B : F →L[ℝ] F →L[ℝ] F) (P : F → Prop)
  (hL : ∀ x, B e x = x) (hR : ∀ x, B x e = x) (he : P e)
  (hm : ∀ x y, P x → P y → P (B x y))

include hL hR he hm in
theorem neighborhood [FiniteDimensional ℝ F]
    (h : ∀ L : F →ₗ[ℝ] ℝ, (∀ v ∈ raySet e P, L v = 0) → L = 0) :
    ∀ᶠ x in 𝓝 e, P x := by
  have hall : Submodule.span ℝ (raySet e P) = ⊤ := by
    by_contra hn
    obtain ⟨L,hnL,hL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    exact hnL (h L (fun _ hv ↦ hL (Submodule.subset_span hv)))
  let b := Module.finBasis ℝ F
  let T (i) := (toSpanSingleton ℝ (b i)).comp (b.coord i).toContinuousLinearMap
  have hr (s : Finset (Fin (Module.finrank ℝ F))) : realized e P (∑ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty => simpa using zero e P he
    | insert i s hs ih =>
      rw [Finset.sum_insert hs]
      exact add e B P hL hR hm (ray e B P hL hR he hm (by rw [hall]; trivial) _) ih
  have hid : ∑ i, T i = (ContinuousLinearEquiv.refl ℝ F).toContinuousLinearMap := by
    ext x
    have hsum (s : Finset (Fin (Module.finrank ℝ F))) : (∑ i ∈ s,T i) x = ∑ i ∈ s,T i x := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,add_apply,ih]
    rw [hsum]
    exact b.sum_repr x
  have hh := hr Finset.univ
  rw [hid] at hh
  obtain ⟨f,hf,hd,hg⟩ := hh
  have hmap := hd.map_nhds_eq_of_equiv
  rw [hf] at hmap
  rw [← hmap]
  exact hg

end Rays
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
