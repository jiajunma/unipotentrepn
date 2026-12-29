import CombUnipotent.Analysis.NativeRallisReductiveAxis
import CombUnipotent.Analysis.NativeRallisReductiveTensor

/-! # The Lie bracket by differentiating covariance -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E} [ContinuousSMul ℂ E]

def infinitesimal (c : Frame V n) (D : Fin n → E →L[ℂ] E) (X : c.lie) : E →L[ℂ] E :=
  derived D (c.a.equivFun X)

theorem infinitesimal_axis (i : Fin n) : infinitesimal c D (c.a i) = D i := by
  rw [infinitesimal,Model.basis_vector,derived_axis]

theorem infinitesimal_expand (X : c.lie) (x : E) :
    infinitesimal c D X x = ∑ j, ((c.a.equivFun X j) : ℂ) • D j x := by
  simp [infinitesimal,derived]

theorem variation_axis [FiniteDimensional ℝ R] (M : Model G R c) (i : Fin n)
    (X : c.lie) (j : Fin n) :
    HasDerivAt (fun t ↦ c.a.equivFun (M.realAd (M.chart.d i t) X) j)
      (c.a.equivFun (c.bracketReal (c.a i) X) j) 0 := by
  have hv := M.real_variation ((LinearMap.proj j).comp c.a.equivFun.toLinearMap) (c.a i) X
  rw [M.path_axis] at hv
  exact hv

theorem bracket [FiniteDimensional ℝ R] [IsTopologicalGroup G] [SeparatingDual ℂ E]
    (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (i : Fin n) (X : c.lie) (x : E) :
    D i (infinitesimal c D X x) =
      infinitesimal c D X (D i x) + infinitesimal c D (c.bracketReal (c.a i) X) x := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let u (j : Fin n) (t : ℝ) := c.a.equivFun (M.realAd (M.chart.d i t) X) j
  let v (j : Fin n) (t : ℝ) := L (D j (π (M.chart.d i t) x))
  have hv (j) : HasDerivAt (v j) (L (D j (D i x))) 0 :=
    test_zero hd i x (L.comp (D j))
  have hh := moving_coefficients u v _ _ (variation_axis M i X) hv
  have he : (fun t ↦ ∑ j, u j t • v j t) =
      fun t ↦ L (π (M.chart.d i t) (infinitesimal c D X x)) := by
    funext t
    rw [infinitesimal,M.chart.covariance hs hd,← M.coordinates_ad,derived_apply]
  have hz : M.chart.d i 0 = 1 := (M.chart.dir (axis i)).zero
  rw [he] at hh
  simp only [u,v,hz,M.ad_one,map_one,one_apply_eq_self] at hh
  rw [map_add]
  simp only [infinitesimal,derived_apply]
  exact (test_zero hd i (infinitesimal c D X x) L).unique hh

end BMSZ.Analysis.OpenCell.Reductive
