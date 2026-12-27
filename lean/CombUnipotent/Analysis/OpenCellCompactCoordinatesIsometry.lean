import CombUnipotent.Analysis.OpenCellCompactCoordinatesDimension

/-! # The compact action on the dual inherits isometry -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

open scoped InnerProductSpace
variable {E U₁ : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup U₁] [Module ℂ U₁] [TopologicalSpace U₁]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {j : E →L[ℂ] H} {v : U₁ →L⋆[ℂ] H}
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G → U₁ →L[ℂ] U₁}
  {B : Pairing E U₁}
  (hp : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hd : DenseRange j)
  (h : ∀ g x y, B (π g x) (σ g y) = B x y)
  (hj : ∀ l : A.native.K, ∀ x, ‖j (π l x)‖ = ‖j x‖)

include hp hd h hj in
theorem dual_norm_le (l : A.native.K) (y : U₁) : ‖v (σ l y)‖ ≤ ‖v y‖ := by
  have he (x : E) : ‖⟪v (σ l y),j x⟫_ℂ‖ ≤ ‖v y‖ * ‖j x‖ := by
    have ht := h l (π (l : A.G)⁻¹ x) y
    rw [← show π ((l : A.G) * (l : A.G)⁻¹) x = π l (π (l : A.G)⁻¹ x) from
      congrArg (fun L : E →L[ℂ] E ↦ L x) (map_mul π _ _),mul_inv_cancel,map_one] at ht
    change B x (σ l y) = _ at ht
    rw [← hp,ht,hp,← hj l⁻¹ x]
    exact norm_inner_le_norm _ _
  have hh : ∀ x : H, ‖⟪v (σ l y),x⟫_ℂ‖ ≤ ‖v y‖ * ‖x‖ := by
    intro w
    refine hd.induction_on w ?_ he
    · exact isClosed_le (continuous_const.inner continuous_id |>.norm)
        (continuous_const.mul continuous_id.norm)
  have hc := hh (v (σ l y))
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hc
  nlinarith [norm_nonneg (v y),norm_nonneg (v (σ l y))]

include hp hd h hj in
theorem dual_norm (l : A.native.K) (y : U₁) : ‖v (σ l y)‖ = ‖v y‖ := by
  have e : v (σ (l⁻¹ : A.native.K) (σ l y)) = v y := by
    apply ext_inner_right ℂ
    have he (x : E) :
        ⟪v (σ (l⁻¹ : A.native.K) (σ l y)),j x⟫_ℂ = ⟪v y,j x⟫_ℂ := by
      have ht := h (l⁻¹ : A.native.K) (π l x) (σ l y)
      rw [← show π ((l : A.G)⁻¹ * l) x = π (l⁻¹ : A.native.K) (π l x) from
        congrArg (fun L : E →L[ℂ] E ↦ L x) (map_mul π _ _),inv_mul_cancel,map_one,h] at ht
      rw [← hp,← hp]
      exact ht
    exact fun x ↦ congrFun (hd.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext he)) x
  have ht := dual_norm_le hp hd h hj l⁻¹ (σ l y)
  rw [e] at ht
  exact le_antisymm (dual_norm_le hp hd h hj l y) ht

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
