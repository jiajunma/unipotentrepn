import CombUnipotent.Analysis.OpenCellCompactSiegelMiddle

/-! # Proper matrix heights for the two groups of the doubled diagram -/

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
variable {K : Type*} [Group K] {i : K →* J}
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [TopologicalSpace J]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem proper_height {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : G →* (V →L[ℝ] V)) (hp : IsProperMap T) : IsProperMap (graph T) := by
  have hc : Continuous (graph T) := hp.continuous.prodMk (hp.continuous.comp continuous_inv)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc,fun K hk ↦ ?_⟩
  apply (hp.isCompact_preimage (hk.image continuous_fst)).of_isClosed_subset (hk.isClosed.preimage hc)
  exact fun g hg ↦ ⟨graph T g,hg,rfl⟩

variable [TopologicalSpace L] [CompactSpace L]

include R hj hd in
omit [FiniteDimensional ℝ Z] in
theorem heights (hI : W.Image i b) (hY : Stabilizers Y i₁ j₁)
    (ht : Continuous T) (ha : Continuous a) (hb : Continuous b)
    (hi : Continuous i₁) (hk : IsCompact {h | B h = 1}) :
    IsProperMap (graph A) ∧ IsProperMap (graph B) := by
  have hr := W.closed_right M hj hd R hI
  have h₁ := continuous_left R ht ha
  have h₂ := continuous_right R ht hb
  have h₀ : IsCompact {g | A g = 1} := by
    apply (isCompact_range hi).of_isClosed_subset (isClosed_eq h₁ continuous_const)
    intro g hg
    exact hY.compact g ⟨LinearIsometryEquiv.refl ℝ U,fun u ↦ by
      rw [show A g = 1 from hg]
      rfl⟩
  exact ⟨proper_height A (proper_matrix A h₁ (closed_middle Y hY hr) h₀),
    proper_height B (proper_matrix B h₂ hr hk)⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
