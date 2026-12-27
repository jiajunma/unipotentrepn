import CombUnipotent.Analysis.OpenCellCompactPolarPlane

/-! # Compact representatives in the matrix model of the open cell -/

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

/-- The compact embedding covers all orthogonal isometries of the ambient
form commuting with the prescribed extra operators. -/
def CompactFull (i : K →* J) : Prop :=
  ∀ k : WithLp 2 (U × D) ≃ₗᵢ[ℝ] WithLp 2 (U × D),
    (∀ n x, k (W.aux n x) = W.aux n (k x)) →
    (∀ x y, W.d (k x).ofLp.2 (k y).ofLp.2 - W.u (k x).ofLp.1 (k y).ofLp.1 =
      W.d x.ofLp.2 y.ofLp.2 - W.u x.ofLp.1 y.ofLp.1) →
    ∃ s : K, ∀ x, T (i s) x.ofLp = (k x).ofLp

include hd in
omit [FiniteDimensional ℝ Z] in
theorem compact_full (hk : W.CompactFull i) :
    CompactFlags.Full (W.ambient M hj) (hilbertMatrix T) i := by
  intro k h₁ h₂
  obtain ⟨s,hs⟩ := hk k h₁ (by
    intro x y
    rw [← W.ambient_form M hj hd,← W.ambient_form M hj hd]
    simp only [Hyperbolic.Space.form,← h₂,k.inner_map_map])
  exact ⟨s,fun x ↦ congrArg (WithLp.toLp 2) (hs x)⟩

include hR hj hd in
theorem iwasawa (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
    (R : Diagonal Y P T a b) (hk : W.CompactFull i) :
    ∀ t : J, ∃ p : P, ∃ k, t = p * i k := by
  apply CompactFlags.decompose (W.ambient M hj) (W.ambient_isometry M hR hj)
    (hilbertPlane_dim Y hs) (W.plane_null M hj hd) W.plane_stable
    _ _ _ _ (parabolic R) (W.compact_full M hj hd hk)
  · intro x
    rw [hilbertMatrix,map_one]
    rfl
  · intro g h x
    rw [hilbertMatrix,map_mul]
    rfl
  · intro g x y
    rw [W.ambient_form M hj hd,W.ambient_form M hj hd]
    exact W.preserve g x.ofLp y.ofLp
  · intro n g x
    exact congrArg (WithLp.toLp 2) (W.commute n g x.ofLp)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
