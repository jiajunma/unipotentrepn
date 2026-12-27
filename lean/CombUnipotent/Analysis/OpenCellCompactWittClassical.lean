import CombUnipotent.Analysis.OpenCellCompactWittExtension
import CombUnipotent.Analysis.OpenCellCompactOrbitWitt

/-! # Witt extension from the defining matrix group and the dimension identity -/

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
variable (W : Forms Y T I)

/-- The matrix image contains every isometry respecting the extra operators.
For a covering group this is the surjectivity part of the definition. -/
def Full : Prop :=
  ∀ L : D ≃ₗ[ℝ] D, (∀ i x, L (W.b i x) = W.b i (L x)) →
    (∀ x y, W.d (L x) (L y) = W.d x y) → ∃ h, ∀ x, B h x = L x

theorem extends_of_full (M : Hyperbolic.Space W.b) (hm : ∀ x y, W.d x y = M.form x y)
    (hd : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
    (hg : W.Full) : W.Extends := by
  intro e f he hf hi hj hs ht
  have hr (z : Z) (x : U × Z) : M.form (e (0,z)) (e x) = 0 := by
    rw [← hm,hs]
    have h0 := W.split 0 x.1 0 0
    rw [map_zero,map_zero,zero_add,add_zero,W.zero] at h0
    exact h0.symm
  have heq (x y) : M.form (e x) (e y) = M.form (f x) (f y) := by
    rw [← hm,← hm,hs,ht]
  obtain ⟨L,hL,hc,hf'⟩ := M.extend he hd hr hf hi hj heq
  obtain ⟨h,hh⟩ := hg L hc (fun x y ↦ by rw [hm,hm,hf'])
  exact ⟨h,fun x ↦ (hh _).trans (hL x)⟩

end Forms
end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
