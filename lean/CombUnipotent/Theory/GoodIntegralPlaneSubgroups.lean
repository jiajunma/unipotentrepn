import CombUnipotent.Theory.GoodIntegralPlaneExp

/-! # Exponentials in the ambient, parabolic and compact subgroups -/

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

def parabolicTangent := W.tangent M ⊓ preserving (planeMap Y).range

include hR hj hd hs in
theorem tangent_sup :
    W.tangent M = parabolicTangent W M ⊔ W.compactTangent M := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro v hv
  obtain ⟨w,hw,hp⟩ := tangent_split W M hR hj hd hs v hv
  exact Submodule.mem_sup.mpr ⟨v - w,⟨(W.tangent M).sub_mem hv hw.1,hp⟩,w,hw,
    sub_add_cancel _ _⟩

include hd hI in
omit [FiniteDimensional ℝ Z] in
theorem ambient_exp (v) (hv : v ∈ W.tangent M) (t : ℝ) : exp (t • v) ∈ Set.range T := by
  have h := OneParam.exp_preserves (W.ambientForm M) W.extra v hv t
  let L := exp (t • v)
  let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • v))
  have hf (x y : U × D) :
      W.d (e x).2 (e y).2 - W.u (e x).1 (e y).1 = W.d x.2 y.2 - W.u x.1 y.1 := by
    rw [← W.ambient_apply M hd,← W.ambient_apply M hd]
    exact h.1 _ _
  obtain ⟨g,hg⟩ := hI.ambient e h.2 hf
  exact ⟨g,ContinuousLinearMap.ext hg⟩

include hd hI R in
omit [FiniteDimensional ℝ Z] in
theorem parabolic_exp (v) (hv : v ∈ parabolicTangent W M) (t : ℝ) :
    exp (t • v) ∈ Set.range (T.comp P.subtype) := by
  obtain ⟨g,hg⟩ := ambient_exp W M hd hI v hv.1 t
  have h : g ∈ P := by
    rw [R.flag]
    intro x z
    obtain ⟨w,hw⟩ := exp_mem hv.2 t _ (LinearMap.mem_range_self _ (x,z))
    refine ⟨w.1,w.2,?_⟩
    rw [hg]
    exact hw.symm
  exact ⟨⟨g,h⟩,hg⟩

include hd hI in
omit [FiniteDimensional ℝ Z] in
theorem compact_exp (v) (hv : v ∈ W.compactTangent M) (t : ℝ) :
    exp (t • v) ∈ Set.range (T.comp i) := by
  obtain ⟨g,hg⟩ := ambient_exp W M hd hI v hv.1 t
  have he := OneParam.exp_preserves (euclidean U D) W.extra v hv.2 t
  obtain ⟨k,hk⟩ := hI.compact g (by intro x y; rw [hg]; exact he.1 x y)
  exact ⟨k,(ContinuousLinearMap.ext hk).trans hg⟩

end Directional

end BMSZ.Theory.GoodIntegral
