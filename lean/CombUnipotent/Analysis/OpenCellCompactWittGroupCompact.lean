import CombUnipotent.Analysis.OpenCellCompactWittGroupCommutation

/-! # The target compact decomposition for non-maximal flags -/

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

variable {K : Type*} [Group K] {i : K →* H}


def CompactImage (_W : Coordinates B U Z I) (i : K →* H) : Prop :=
  ∀ g, (∃ k, g = i k) ↔ ∀ x y, ⟪B g x,B g y⟫_ℝ = ⟪x,y⟫_ℝ

theorem compact_norm (hi : W.CompactImage i) (k : K) (x) : ‖B (i k) x‖ ≤ ‖x‖ := by
  have hx := (hi _).mp ⟨k,rfl⟩ x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hx
  nlinarith [norm_nonneg x,norm_nonneg (B (i k) x)]

theorem compact_image (hi : W.CompactImage i) (e : D ≃ₗᵢ[ℝ] D)
    (he : ∀ n x, e (W.b n x) = W.b n (e x))
    (hr : ∀ x, e (W.M.R x) = W.M.R (e x)) :
    ∃ k, ∀ x, B (i k) x = e x := by
  obtain ⟨g,hg⟩ := W.full e.toLinearEquiv he (fun x y ↦ by
    change W.M.form (e x) (e y) = _
    rw [Hyperbolic.Space.form,← hr,e.inner_map_map]
    rfl)
  obtain ⟨k,hk⟩ := (hi g).mpr (fun x y ↦ by rw [hg,hg]; exact e.inner_map_map _ _)
  exact ⟨k,hk ▸ hg⟩

theorem decompose (hi : W.CompactImage i) (g : H) : ∃ p ∈ W.flag, ∃ k, g = p*i k := by
  let u := (B g⁻¹).toLinearMap.comp W.l.toLinearMap
  have h₁ (x) : B g (B g⁻¹ x) = x := by
    rw [← comp_apply,← mul_def,← map_mul,mul_inv_cancel,map_one]
    rfl
  have hu (n x) : u (W.c n x) = W.b n (u x) := by
    change B g⁻¹ (W.l (W.c n x)) = _
    rw [← W.flag_op,W.commute]
    rfl
  have hinj : Function.Injective u := by
    intro x y he
    apply W.l.injective
    exact (h₁ _).symm.trans ((congrArg (B g) he).trans (h₁ _))
  have hz (x y) : W.M.form (u x) (u y) = 0 :=
    (W.preserve g⁻¹ _ _).trans (W.null x y)
  obtain ⟨e,hk,he,hr⟩ := CompactFlags.take_arbitrary W.M W.isometry W.l W.null
    (fun n x ↦ (W.flag_op n x).symm) hu hinj hz
  obtain ⟨k,hki⟩ := W.compact_image hi e he hr
  refine ⟨g*i k,?_,k⁻¹,by simp⟩
  intro z
  obtain ⟨x,hx⟩ := hk z
  refine ⟨x,?_⟩
  rw [map_mul,mul_def,comp_apply,hki,hx]
  exact h₁ _

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
