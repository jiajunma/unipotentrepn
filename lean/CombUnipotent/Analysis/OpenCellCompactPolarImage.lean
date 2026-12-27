import CombUnipotent.Analysis.OpenCellCompactPolarIwasawa

/-! # Matrix image conditions for the ambient and embedded groups -/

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

/-- The defining matrix group of the ambient space, with the compact
subgroup and the subgroup fixing the first summand pointwise. The two
subgroups only need to realize the prescribed matrices, not a chosen lift. -/
structure Image (i : K →* J) (b : H →* J) : Prop where
  ambient : ∀ L : (U × D) ≃ₗ[ℝ] (U × D),
    (∀ n x, L (W.a n x.1,W.b n x.2) = (W.a n (L x).1,W.b n (L x).2)) →
    (∀ x y, W.d (L x).2 (L y).2 - W.u (L x).1 (L y).1 = W.d x.2 y.2 - W.u x.1 y.1) →
    ∃ t, ∀ x, T t x = L x
  compact : ∀ t, (∀ x y, ⟪(T t x).1,(T t y).1⟫_ℝ + ⟪(T t x).2,(T t y).2⟫_ℝ =
      ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ) → ∃ k, ∀ x, T (i k) x = T t x
  fixed : ∀ t, (∀ u, T t (u,0) = (u,0)) → ∃ h, ∀ x, T (b h) x = T t x

namespace Image
variable {W}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem full (h : W.Image i b) (R : Diagonal Y P T a b) : W.Full := by
  intro L hL hF
  let K := (LinearEquiv.refl ℝ U).prodCongr L
  obtain ⟨t,ht⟩ := h.ambient K
    (fun n x ↦ Prod.ext rfl (hL n x.2))
    (fun x y ↦ congrArg (· - W.u x.1 y.1) (hF x.2 y.2))
  obtain ⟨s,hs⟩ := h.fixed t (fun u ↦ (ht (u,0)).trans (Prod.ext rfl (map_zero L)))
  refine ⟨s,fun x ↦ ?_⟩
  have e := (hs (0,x)).trans (ht _)
  rw [R.right] at e
  exact congrArg Prod.snd e

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem compactFull (h : W.Image i b) : W.CompactFull i := by
  intro k hk hp
  let e := WithLp.linearEquiv 2 ℝ (U × D)
  let L := e.symm.trans (k.toLinearEquiv.trans e)
  obtain ⟨t,ht⟩ := h.ambient L
    (fun n x ↦ congrArg WithLp.ofLp (hk n (e.symm x)))
    (fun x y ↦ hp (e.symm x) (e.symm y))
  have he (x y) : ⟪(T t x).1,(T t y).1⟫_ℝ + ⟪(T t x).2,(T t y).2⟫_ℝ =
      ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ := by
    rw [ht,ht]
    exact k.inner_map_map (e.symm x) (e.symm y)
  obtain ⟨s,hs⟩ := h.compact t he
  exact ⟨s,fun x ↦ (hs _).trans (ht _)⟩

end Image

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
