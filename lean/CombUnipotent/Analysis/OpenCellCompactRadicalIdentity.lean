import CombUnipotent.Analysis.OpenCellCompactRadicalConjugate

/-! # Two dilations detect any character of the two-step radical -/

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

variable {s r₂ r₃ : S}
  (h₂ : (∀ u, B (η r₂) (Y.j u) = Y.j u) ∧
    (∀ z, B (η r₂) (Y.l z) = (2:ℝ) • Y.l z) ∧
    (∀ z, B (η r₂) (M.dual (firstTwo_injective Y) z) =
      (2:ℝ)⁻¹ • M.dual (firstTwo_injective Y) z))
  (h₃ : (∀ u, B (η r₃) (Y.j u) = Y.j u) ∧
    (∀ z, B (η r₃) (Y.l z) = (3:ℝ) • Y.l z) ∧
    (∀ z, B (η r₃) (M.dual (firstTwo_injective Y) z) =
      (3:ℝ)⁻¹ • M.dual (firstTwo_injective Y) z))
  (hn : η s ∈ Q.N)

include R hd hs h₂ h₃ hn in
theorem dilation_identity :
    B (η ((r₂*s*r₂⁻¹)^3)) = B (η ((r₃*s*r₃⁻¹)*s^3)) := by
  let n := B (η s)
  let f := B (η (r₂*s*r₂⁻¹))
  let g := B (η (r₃*s*r₃⁻¹))
  have hL (z) : n (Y.l z) = Y.l z := Y.radical _ hn z
  have fL (z) : f (Y.l z) = Y.l z :=
    conjugate_radical (by norm_num) h₂.2.1 (hL z)
  have gL (z) : g (Y.l z) = Y.l z :=
    conjugate_radical (by norm_num) h₃.2.1 (hL z)
  have middle (u) : f (f (f (Y.j u))) = g (n (n (n (Y.j u)))) := by
    obtain ⟨z,hz⟩ := Y.trivial _ hn u
    change n (Y.j u) = Y.j u + Y.l z at hz
    have fe : f (Y.j u) = Y.j u + (2:ℝ) • Y.l z := conjugate_middle h₂.1 h₂.2.1 hz
    have ge : g (Y.j u) = Y.j u + (3:ℝ) • Y.l z := conjugate_middle h₃.1 h₃.2.1 hz
    simp only [fe,ge,hz,fL,gL,hL,map_add,map_smul]
    module
  have opposite (z) :
      f (f (f (M.dual (firstTwo_injective Y) z))) =
        g (n (n (n (M.dual (firstTwo_injective Y) z)))) := by
    obtain ⟨u,y,hy⟩ := W.opposite_translate M hd hs R hn z
    obtain ⟨w,hw⟩ := Y.trivial _ hn u
    change n (Y.j u) = Y.j u + Y.l w at hw
    let v := M.dual (firstTwo_injective Y) z
    change n v = Y.j u + Y.l y + v at hy
    have fe : f (Y.j u) = Y.j u + (2:ℝ) • Y.l w := conjugate_middle h₂.1 h₂.2.1 hw
    have ge : g (Y.j u) = Y.j u + (3:ℝ) • Y.l w := conjugate_middle h₃.1 h₃.2.1 hw
    have fv : f v = (2:ℝ) • Y.j u + ((2:ℝ)*2) • Y.l y + v :=
      W.conjugate_opposite M (by norm_num) h₂.1 h₂.2.1 h₂.2.2 hy
    have gv : g v = (3:ℝ) • Y.j u + ((3:ℝ)*3) • Y.l y + v :=
      W.conjugate_opposite M (by norm_num) h₃.1 h₃.2.1 h₃.2.2 hy
    change f (f (f v)) = g (n (n (n v)))
    simp only [fe,ge,hy,hw,fv,gv,fL,gL,hL,map_add,map_smul]
    module
  rw [map_pow,map_pow,map_mul η (r₃*s*r₃⁻¹),map_pow,map_mul B,map_pow]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := (W.targetFrame M hd hs).surjective x
  rw [W.frame_apply]
  simp only [pow_succ,pow_zero,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply]
  change f (f (f _)) = g (n (n (n _)))
  simp only [map_add,fL,gL,hL,middle,opposite]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
