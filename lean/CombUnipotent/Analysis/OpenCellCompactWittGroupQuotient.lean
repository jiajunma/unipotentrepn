import CombUnipotent.Analysis.OpenCellCompactWittGroupMiddle

/-! # The induced isometry on the middle quotient and the Levi decomposition -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)
variable {G : Type*} [Group G] {m : G →* H} {A : G →* (U →L[ℝ] U)}
open ContinuousLinearMap
variable {W} (M : W.Middle A m)


def middleEnd (W : Coordinates B U Z I) (g) :=
  (adjoint W.j.toContinuousLinearMap).toLinearMap.comp ((B g).toLinearMap.comp W.j.toLinearMap)

theorem middleEnd_apply {g} (hg : g ∈ W.flag) (u) :
    ∃ z, B g (W.j u) = W.j (W.middleEnd g u) + W.l z := by
  obtain ⟨v,z,he⟩ := W.quotient hg u
  have h : W.middleEnd g u = v := by
    change adjoint W.j.toContinuousLinearMap (B g (W.j u)) = v
    rw [he,map_add,Gram.left_inverse,Gram.adjoint_zero W.j (W.orth z),add_zero]
  exact ⟨z,h.symm ▸ he⟩

theorem middleEnd_op {g} (hg : g ∈ W.flag) (i u) :
    W.middleEnd g (W.a i u) = W.a i (W.middleEnd g u) := by
  obtain ⟨z,hz⟩ := W.middleEnd_apply hg u
  obtain ⟨w,hw⟩ := W.middleEnd_apply hg (W.a i u)
  rw [← W.middle_op,W.commute,hz,map_add,W.middle_op,W.flag_op] at hw
  exact (W.unique_middle hw).symm

theorem middleEnd_preserve {g} (hg : g ∈ W.flag) (x y) :
    W.M.form (W.j (W.middleEnd g x)) (W.j (W.middleEnd g y)) = W.M.form (W.j x) (W.j y) := by
  obtain ⟨z,hz⟩ := W.middleEnd_apply hg x
  obtain ⟨w,hw⟩ := W.middleEnd_apply hg y
  rw [← W.preserve g (W.j x) (W.j y),hz,hw,W.pair_plane]

theorem middleEnd_injective {g} (hg : g ∈ W.flag) : Function.Injective (W.middleEnd g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := W.J.surjective x
  have he := W.middleEnd_preserve hg x y
  rw [W.pair_middle,W.pair_middle,hx,inner_zero_left,hy] at he
  exact inner_self_eq_zero.mp he.symm

include M in
theorem Middle.factor {h} (hh : h ∈ W.flag) :
    ∃ g r, r ∈ W.levi ∧ ∃ n ∈ W.radicalGroup, h = m g*r*n := by
  let L := LinearEquiv.ofBijective (W.middleEnd h) ⟨W.middleEnd_injective hh,
    LinearMap.injective_iff_surjective.mp (W.middleEnd_injective hh)⟩
  obtain ⟨g,hg⟩ := M.full L (W.middleEnd_op hh) (W.middleEnd_preserve hh)
  have hf (u) : m u ∈ W.flag := (show W.Stable (m u) from
    fun z ↦ ⟨z,M.split u _ (W.orth z)⟩)
  have hm : m g⁻¹*h ∈ W.small := by
    refine ⟨W.flag.mul_mem (hf _) hh,fun x ↦ ?_⟩
    obtain ⟨z,hz⟩ := W.middleEnd_apply hh x
    refine ⟨z,?_⟩
    change B h (W.j x) = W.j (L x) + _ at hz
    rw [map_mul,mul_def,comp_apply,hz,map_add,← hg,M.action,M.split _ _ (W.orth z),
      ← comp_apply,← mul_def,← map_mul,inv_mul_cancel,map_one]
    rfl
  obtain ⟨r,hr,n,hn,e⟩ := (W.small_factor _).mp hm
  exact ⟨g,r,hr,n,hn,by rw [mul_assoc,← e,map_inv,mul_inv_cancel_left]⟩

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
