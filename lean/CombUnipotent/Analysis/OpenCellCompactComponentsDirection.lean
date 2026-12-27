import CombUnipotent.Analysis.OpenCellCompactTenInstances

/-! # A simultaneous skew direction for two orthogonal blocks -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Component
open ContinuousLinearMap
variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
local notation "Mat" => (U × D) →L[ℝ] (U × D)

def variation (g h : Mat) : Mat :=
  (inl ℝ U D).comp ((fst ℝ U D).comp (g.comp ((inr ℝ U D).comp (snd ℝ U D)))) -
  (inr ℝ U D).comp ((snd ℝ U D).comp (h.comp ((inl ℝ U D).comp (fst ℝ U D))))

theorem apply (g h : Mat) (x : U × D) :
    variation g h x = ((g (0,x.2)).1,-(h (x.1,0)).2) := by
  change ((g (0,x.2)).1,(0:D)) - ((0:U),(h (x.1,0)).2) = _
  simp

theorem skew (F : U × D →ₗ[ℝ] U × D →ₗ[ℝ] ℝ)
    (h₁ : ∀ x y : U × D, F (x.1,0) y = F x (y.1,0))
    (h₂ : ∀ x y : U × D, F (0,x.2) y = F x (0,y.2))
    (g h : Mat) (hg : ∀ x y, F (g x) (g y) = F x y)
    (hi : ∀ x, g (h x) = x) (x y : U × D) :
    F (variation g h x) y + F x (variation g h y) = 0 := by
  have hl (u v) : F (g u) v = F u (h v) := by simpa only [hi] using hg u (h v)
  have hr (u v) : F (h u) v = F u (g v) := by simpa only [hi] using (hg (h u) v).symm
  change F (((g (0,x.2)).1,(0:D))-((0:U),(h (x.1,0)).2)) y +
    F x (((g (0,y.2)).1,(0:D))-((0:U),(h (y.1,0)).2)) = 0
  rw [map_sub,LinearMap.sub_apply,map_sub,h₁,h₂,hl,hr,h₂,h₁]
  abel

theorem aux (g h : Mat) (a : U →ₗ[ℝ] U) (b : D →ₗ[ℝ] D)
    (hg : ∀ x : U × D, g (a x.1,b x.2) = (a (g x).1,b (g x).2))
    (hh : ∀ x : U × D, h (a x.1,b x.2) = (a (h x).1,b (h x).2))
    (v : U × D) :
    variation g h (a v.1,b v.2) = (a (variation g h v).1,b (variation g h v).2) := by
  have hx := hg (0,v.2)
  have hy := hh (v.1,0)
  simp only [map_zero] at hx hy
  rw [apply,apply,hx,hy,map_neg]

end Component
end Compact
end BMSZ.Analysis.OpenCell
