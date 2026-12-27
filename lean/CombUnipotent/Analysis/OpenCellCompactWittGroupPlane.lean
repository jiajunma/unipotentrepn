import CombUnipotent.Analysis.OpenCellCompactWittGroupData

/-! # Three-block coordinates and the perpendicular of the flag -/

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


def frame := W.M.basis W.injective W.size W.radical
def dual := W.M.dual W.injective

theorem frame_apply (x) : W.frame x = W.j x.1.1 + W.l x.1.2 + W.dual x.2 := rfl

theorem dual_pair (x z) : W.M.form (W.plane x) (W.dual z) = ⟪z,x.2⟫_ℝ :=
  W.M.dual_pair W.injective W.radical _ _

theorem frame_ops (i x) :
    W.frame ((W.a i x.1.1,W.c i x.1.2),W.M.opposite W.c i x.2) = W.b i (W.frame x) :=
  W.M.complete_commute W.injective W.ops i x

theorem flag_pair (z x) : W.M.form (W.l z) (W.frame x) = ⟪x.2,z⟫_ℝ := by
  have ht := W.dual_pair (0,z) x.2
  rw [W.plane_apply,map_zero,zero_add] at ht
  rw [W.frame_apply,W.M.add_right,ht,W.M.add_right,W.null_left,W.null,add_zero,zero_add]

theorem perp (x : D) (h : ∀ z, W.M.form (W.l z) x = 0) : ∃ u z, x = W.j u + W.l z := by
  obtain ⟨y,rfl⟩ := W.frame.surjective x
  have he : y.2 = 0 := inner_self_eq_zero.mp ((W.flag_pair y.2 y).symm.trans (h y.2))
  exact ⟨_,_,by rw [W.frame_apply,he,map_zero,add_zero]⟩

theorem lift (L : D →ₗ[ℝ] D) (hc : ∀ i x, L (W.b i x) = W.b i (L x))
    (hp : ∀ x y, W.M.form (L x) (L y) = W.M.form x y) :
    ∃ h, ∀ x, B h x = L x := by
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := hp x (W.M.R.symm x)
    rw [hx,W.M.zero_left,Hyperbolic.Space.form,W.M.R.apply_symm_apply] at h
    exact inner_self_eq_zero.mp h.symm
  exact W.full (LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩) hc hp

theorem unique_middle {u v : U} {z w : Z} (h : W.j u + W.l z = W.j v + W.l w) : u = v :=
  congrArg Prod.fst (W.injective (a₁ := (u,z)) (a₂ := (v,w)) h)

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
