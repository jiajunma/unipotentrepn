import CombUnipotent.Analysis.OpenCellCompactPolarAmbient

/-! # The actual diagonal plane is maximal isotropic in the Hilbert direct sum -/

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

def hilbertPlane (Y : Gram.Witt Q A B Z) : U × Z →ₗ[ℝ] WithLp 2 (U × D) :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (planeMap Y)

def hilbertMatrix (T : J →* ((U × D) →L[ℝ] (U × D))) (x : J) :
    WithLp 2 (U × D) →ₗ[ℝ] WithLp 2 (U × D) :=
  (WithLp.linearEquiv 2 ℝ _).symm.conj (T x).toLinearMap

theorem hilbertPlane_dim (Y : Gram.Witt Q A B Z)
    (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z) :
    Module.finrank ℝ (WithLp 2 (U × D)) = 2 * Module.finrank ℝ (hilbertPlane Y).range := by
  have hu : Function.Injective (hilbertPlane Y) := by
    intro x y h
    have he : planeMap Y x = planeMap Y y := congrArg WithLp.ofLp h
    exact (Extension.plane_retract Y x).symm.trans ((congrArg (planeProject Y) he).trans
      (Extension.plane_retract Y y))
  rw [(WithLp.linearEquiv 2 ℝ (U × D)).finrank_eq,LinearMap.finrank_range_of_inj hu,
    Module.finrank_prod,Module.finrank_prod,hs]
  omega

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem parabolic (R : Diagonal Y P T a b) (t) :
    t ∈ P ↔ ∀ x ∈ (hilbertPlane Y).range, hilbertMatrix T t x ∈ (hilbertPlane Y).range := by
  rw [R.flag]
  constructor
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨u,z,he⟩ := h x.1 x.2
    exact ⟨(u,z),congrArg (WithLp.toLp 2) he.symm⟩
  · intro h u z
    obtain ⟨x,hx⟩ := h _ (LinearMap.mem_range_self _ (u,z))
    exact ⟨x.1,x.2,congrArg WithLp.ofLp hx.symm⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] in
theorem plane_stable (n : I) (x) (hx : x ∈ (hilbertPlane Y).range) :
    W.aux n x ∈ (hilbertPlane Y).range := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨(W.a n y.1,W.c n y.2),?_⟩
  apply (WithLp.linearEquiv 2 ℝ _).injective
  change (W.a n y.1,Y.j (W.a n y.1) + Y.l (W.c n y.2)) =
    (W.a n y.1,W.b n (Y.j y.1+Y.l y.2))
  rw [map_add,W.middle,W.iso]

include hd in
omit [FiniteDimensional ℝ Z] in
theorem plane_null (x) (hx : x ∈ (hilbertPlane Y).range)
    (y) (hy : y ∈ (hilbertPlane Y).range) :
    (W.ambient M hj).form x y = 0 := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  rw [W.ambient_form M hj hd]
  exact sub_eq_zero.mpr (W.split v.1 w.1 v.2 w.2)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
