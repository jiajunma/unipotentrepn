import CombUnipotent.Theory.GoodIntegralPlaneFrame

/-! # The parabolic-compact multiplication chart on the classical group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Compact.Diagonal Analysis.OpenCell.Compact.Diagonal.Forms
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped InnerProductSpace Classical

namespace Directional

variable {G H S X J : Type} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {I : Type} (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {K : Type} [Group K] {i : K →* J}
  (R : Diagonal Y P T a b) (hI : W.Image i b)

open OneParam NormedSpace

variable [TopologicalSpace J] [IsTopologicalGroup J] [T1Space J]
  [TopologicalSpace K] [IsTopologicalGroup K] [T1Space K] [CompactSpace K]

include hR hj hd hs R hI in
theorem diagonal_multiplication (hT : IsProperMap T) (hk : {g | T g = 1}.Finite)
    (hi : Continuous i) (h : Function.Injective i) : Nonempty (Multiplication P i) := by
  refine product_frame T P i _ _ _ (tangent_sup W M hR hj hd hs) hT hk
    (R.closed hT.continuous) hi h (parabolic_exp W M hd R hI) (compact_exp W M hd hI) ?_
  have ht : Tendsto T (𝓝 1) (𝓝 1) := by simpa using hT.continuous.tendsto 1
  filter_upwards [ht.eventually (Cayley.near_read (R := (U × D) →L[ℝ] (U × D)))] with x hx
  exact Cayley.group_back (W.ambientForm M) W.extra (T x) (W.ambient_preserves M hd x) hx.1

end Directional

end BMSZ.Theory.GoodIntegral
