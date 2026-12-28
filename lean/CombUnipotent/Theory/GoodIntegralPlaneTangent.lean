import CombUnipotent.Theory.GoodIntegralPlaneBlock
import CombUnipotent.Analysis.OpenCellCompactOneParamCompact

/-! # The infinitesimal Iwasawa decomposition at the Witt flag -/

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

include hR hs hd in
theorem compatible :
    Plane.Compatible (W.ambient M hj) (hilbertPlane Y).range :=
  ⟨W.ambient_isometry M hR hj,hilbertPlane_dim Y hs,W.plane_null M hj hd,W.plane_stable⟩

include hd in
omit [FiniteDimensional ℝ Z] in
theorem form_coordinates (x y : WithLp 2 (U × D)) :
    (W.ambient M hj).form x y = W.ambientForm M x.ofLp y.ofLp := by
  rw [W.ambient_form M hj hd,W.ambient_apply M hd]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem euclidean_coordinates (x y : WithLp 2 (U × D)) :
    ⟪x,y⟫_ℝ = euclidean U D x.ofLp y.ofLp := by
  rw [WithLp.prod_inner_apply]
  rfl

include hR hj hd hs in
theorem tangent_split (v : (U × D) →L[ℝ] (U × D)) (hv : v ∈ W.tangent M) :
    ∃ w ∈ W.compactTangent M, ∀ x ∈ (planeMap Y).range, (v - w) x ∈ (planeMap Y).range := by
  let e := WithLp.linearEquiv 2 ℝ (U × D)
  let X' := e.symm.conj v.toLinearMap
  have hv' : Plane.Infinitesimal (W.ambient M hj) X' := by
    constructor
    · intro x y
      rw [form_coordinates W M hj hd,form_coordinates W M hj hd]
      exact hv.1 x.ofLp y.ofLp
    · intro i x
      exact e.injective (hv.2 i x.ofLp)
  obtain ⟨Y',hm,ha,hp⟩ := (compatible W M hR hj hd hs).split hv'
  let w := LinearMap.toContinuousLinearMap (e.conj Y')
  have hw : w ∈ W.tangent M := by
    constructor
    · intro x y
      have h := hm.1 (e.symm x) (e.symm y)
      rw [form_coordinates W M hj hd,form_coordinates W M hj hd] at h
      exact h
    · intro i x
      exact congrArg e (hm.2 i (e.symm x))
  refine ⟨w,⟨hw,?_,hw.2⟩,?_⟩
  · intro x y
    have h := ha (e.symm x) (e.symm y)
    rw [euclidean_coordinates,euclidean_coordinates] at h
    exact h
  · rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht⟩ := hp _ (LinearMap.mem_range_self _ z)
    exact ⟨t,congrArg e ht⟩

end Directional

end BMSZ.Theory.GoodIntegral
