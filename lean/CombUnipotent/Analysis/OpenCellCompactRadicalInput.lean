import CombUnipotent.Analysis.OpenCellCompactRadicalCharacters

/-! # Geometric inputs for the target normalization theorem -/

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
variable (C : Stabilizers Y i₁ j₁) (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
  (hf : W.Full)

include Y in
omit [FiniteDimensional ℝ Z] in
theorem lift_central_kernel (h : ∀ h : H, B h = 1 → h ∈ Q.R) (g : G)
    (hg : ∀ u, A g u = u) : ∃ s, m g = η s := by
  have hb : B (m g) = 1 := by
    rw [← extend_action Y g]
    apply ContinuousLinearMap.ext
    intro x
    rw [extend_apply,hg,add_sub_cancel]
    rfl
  exact (Q.subgroup _).mpr ⟨m g,h _ hb,1,Q.N.one_mem,(mul_one _).symm⟩

variable {K : Type*} [Group K] {i : K →* J}

include R C hd hs in
theorem radical_input (hI : W.Image i b)
    (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
    (hN : FaithfulRadical Q B) (ψ : P →* ℂ) (χ₀ : S →* ℂ)
    (n : H) (hn : n ∈ Q.N) :
    ∃ s, η s = n ∧ ψ (smallLift R s) = 1 ∧ χ₀ s = 1 := by
  obtain ⟨s,he,hχ⟩ := W.radical_lift M hd hs R C hk (hI.full R) hN n hn
  exact ⟨s,he,hχ (ψ.comp (smallLift R)),hχ χ₀⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
