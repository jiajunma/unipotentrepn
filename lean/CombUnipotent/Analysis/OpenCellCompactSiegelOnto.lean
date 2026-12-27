import CombUnipotent.Analysis.OpenCellCompactSiegelInverse

/-! # Surjectivity in paired coordinates from the ambient matrix image -/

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

include hR hd hs in
theorem basis_onto (R : Diagonal Y P T a b) (hI : W.Image i b)
    (f : (↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range) →L[ℝ] (↥(hilbertPlane Y).range × ↥(hilbertPlane Y).range)) (hf : (W.planeDatum M hj).preserving f) :
    ∃ p : P, ∀ x, T p (W.planeBasis M hR hj hd hs x) =
       W.planeBasis M hR hj hd hs (f x) := by
  let e := W.planeBasis M hR hj hd hs
  let g := LinearEquiv.ofBijective f.toLinearMap hf.bijective
  let F := e.symm.trans (g.trans e)
  have he (x) : F (e x) = e (f x) := by
    change e (f (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have h₁ (x y) : W.d (e x).2 (e y).2 - W.u (e x).1 (e y).1 =
      (W.planeDatum M hj).form x y := W.basis_form M hR hj hd hs x y
  have h₂ (n : I) (x) : e ((W.planeDatum M hj).extra n x) =
      (W.a n (e x).1,W.b n (e x).2) := W.basis_extra M hR hj hd hs n x
  obtain ⟨t,ht⟩ := hI.ambient F (by
    intro n x
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [← h₂,he,he,hf.2.1,h₂]) (by
    intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [he,he,h₁,h₁,hf.1])
  have hp : t ∈ P := by
    apply (parabolic R _).mpr
    intro x hx
    let w : ↥(hilbertPlane Y).range := ⟨x,hx⟩
    have ho : e (w,0) = x.ofLp := W.basis_zero M hR hj hd hs w
    change WithLp.toLp 2 (T t x.ofLp) ∈ _
    rw [ht,← ho,he]
    exact (W.basis_second M hR hj hd hs _).mpr (hf.2.2 w)
  exact ⟨⟨t,hp⟩,fun x ↦ (ht (e x)).trans (he x)⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
