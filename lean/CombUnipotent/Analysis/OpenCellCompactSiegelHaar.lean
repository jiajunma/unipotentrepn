import CombUnipotent.Analysis.OpenCellCompactSiegelRestriction

/-! # The precise right-translation factor for the Section 7 induction plane -/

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
variable {K : Type*} [Group K] {i : K →* J}
variable [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J] [LocallyCompactSpace J]
  (R : Diagonal Y P T a b) (hI : W.Image i b) (ht : IsProperMap T)
  (dp : Measure P) [dp.IsHaarMeasure]

include hR hd hs hI ht in
theorem right_translate (p : P) (F : P → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (x*p) ∂dp) =
       ENNReal.ofReal (W.modulus M hj R p) * ∫⁻ x, F x ∂dp := by
  have : LocallyCompactSpace P := (R.closed ht.continuous).locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set J))
  rw [(W.siegel M hR hj hd hs R hI ht).right_shift dp p hF,W.siegel_block]
  rfl

include hR hd hs hI ht in
theorem normalized_haar {c₁ c₂ : P →* ℂ}
    (hc : ∀ p : P, ‖c₁ p * c₂ p‖ = W.modulus M hj R p)
    (p : P) (F : P → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (x*p) ∂dp) = (‖c₁ p * c₂ p‖₊ : ℝ≥0∞) * ∫⁻ x, F x ∂dp := by
  rw [W.right_translate M hR hj hd hs R hI ht dp p F hF,← hc]
  congr 1
  exact ENNReal.ofReal_coe_nnreal (p := ‖c₁ p * c₂ p‖₊)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
