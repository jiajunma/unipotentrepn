import CombUnipotent.Analysis.OpenCellCompactRadicalLift

/-! # Conjugation acts with weights one and two on the radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable (R : Diagonal Y P T a b)

variable {r s : S} {t : ℝ}
    (ht : t ≠ 0)
    (h₁ : ∀ u, B (η r) (Y.j u) = Y.j u)
    (h₂ : ∀ z, B (η r) (Y.l z) = t • Y.l z)
    (h₃ : ∀ z, B (η r) (M.dual (firstTwo_injective Y) z) =
        t⁻¹ • M.dual (firstTwo_injective Y) z)

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem conjugate_apply (x : D) :
    B (η (r*s*r⁻¹)) (B (η r) x) = B (η r) (B (η s) x) := by
  change (B _ * B _) x = (B _ * B _) x
  rw [← map_mul,← map_mul η,inv_mul_cancel_right,map_mul η,map_mul]

include h₁ h₂ in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem conjugate_middle {x : U} {z : Z}
    (h : B (η s) (Y.j x) = Y.j x + Y.l z) :
    B (η (r*s*r⁻¹)) (Y.j x) = Y.j x + t • Y.l z := by
  have he := conjugate_apply (η := η) (B := B) (r := r) (s := s) (Y.j x)
  rw [h₁,h,map_add,h₁,h₂] at he
  exact he

include ht h₂ in
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem conjugate_radical {z : Z} (h : B (η s) (Y.l z) = Y.l z) :
    B (η (r*s*r⁻¹)) (Y.l z) = Y.l z := by
  have he := conjugate_apply (η := η) (B := B) (r := r) (s := s) (Y.l z)
  rw [h₂,map_smul,h,h₂] at he
  exact smul_right_injective _ ht he

include ht h₁ h₂ h₃ in
theorem conjugate_opposite {x : U} {y z : Z}
    (h : B (η s) (M.dual (firstTwo_injective Y) z) =
      Y.j x + Y.l y + M.dual (firstTwo_injective Y) z) :
    B (η (r*s*r⁻¹)) (M.dual (firstTwo_injective Y) z) =
      t • Y.j x + (t*t) • Y.l y + M.dual (firstTwo_injective Y) z := by
  have he := conjugate_apply (η := η) (B := B) (r := r) (s := s)
    (M.dual (firstTwo_injective Y) z)
  rw [h₃,map_smul,h,map_add,map_add,h₁,h₂,h₃] at he
  have hf := congrArg (t • ·) he
  simpa only [smul_add,smul_inv_smul₀ ht,smul_smul, mul_inv_cancel₀ ht,one_smul] using hf

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
