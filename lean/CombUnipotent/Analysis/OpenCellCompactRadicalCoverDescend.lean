import CombUnipotent.Analysis.OpenCellCompactWittGroupSmall

/-! # Commutation of the lifts over a preconnected family of matrices -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace RadicalCover
variable {H A : Type*} [Group H] [Monoid A] {B : H →* A} {N : Subgroup H}


variable [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

omit [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
theorem commute_same (h : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z)
    {x y r} (e : B x = B y) (hc : Commute x r) : Commute y r := by
  have hk : B (y*x⁻¹) = 1 := by rw [map_mul,← e,← map_mul,mul_inv_cancel,map_one]
  have hm := (central h hk r).mul_left hc
  rwa [inv_mul_cancel_right] at hm

theorem commute_connected (h : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z)
    (hc : IsClosedMap B) {S : Set A} (hs : IsPreconnected S) (h₀ : 1 ∈ S)
    (hr : S ⊆ Set.range B) (r : H) (hm : ∀ m ∈ S, Commute m (B r)) (x)
    (hx : B x ∈ S) : Commute x r := by
  obtain ⟨z,hz⟩ := h
  let f := fun y ↦ y*r*(r*y)⁻¹
  have hf : Continuous f :=
    (continuous_id.mul continuous_const).mul (continuous_const.mul continuous_id).inv
  have hu (y) (hy : B y ∈ S) : f y = 1 ∨ f y = z := by
    apply hz
    rw [show f y = _ from rfl,map_mul]
    have he : B (y*r) = B (r*y) := by rw [map_mul,map_mul,(hm _ hy).eq]
    rw [he,← map_mul,mul_inv_cancel,map_one]
  by_contra hn
  have hx' : f x ≠ 1 := fun e ↦ hn (mul_inv_eq_one.mp e)
  have hx'' := (hu x hx).resolve_left hx'
  have hc₁ := hc _ (isClosed_eq hf (continuous_const (y := 1)))
  have hc₂ := hc _ (isClosed_eq hf (continuous_const (y := z)))
  have he : S ⊆ B '' {y | f y = 1} ∪ B '' {y | f y = z} := by
    intro a ha
    obtain ⟨y,rfl⟩ := hr ha
    exact (hu y ha).imp (fun h ↦ ⟨y,h,rfl⟩) (fun h ↦ ⟨y,h,rfl⟩)
  obtain ⟨_,_,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := isPreconnected_closed_iff.mp hs _ _ hc₁ hc₂ he
    ⟨1,h₀,1,by simp [f],map_one _⟩ ⟨_,hx,x,hx'',rfl⟩
  have hg := commute_same ⟨z,hz⟩ (ea.trans eb.symm) (r := r) (mul_inv_eq_one.mp ha)
  exact hx' (hx''.trans ((show f b = z from hb).symm.trans (mul_inv_eq_one.mpr hg.eq)))

end RadicalCover

end Compact
end BMSZ.Analysis.OpenCell
