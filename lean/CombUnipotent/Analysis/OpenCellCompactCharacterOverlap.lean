import CombUnipotent.Analysis.OpenCellCompactCharacterSmallValues

/-! # The central compatibility condition in the covering case -/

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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

include Y in
omit [FiniteDimensional ℝ Z] in
theorem overlap_trivial {g : G} {s : S} (h : m g = η s) : A g = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have he : A g x = (1 : U →L[ℝ] U) x := by
    rw [← Y.blocks.compress g 1,map_one,mul_one,h]
    change adjoint Y.j.toContinuousLinearMap (B (η s) (Y.j x)) = x
    obtain ⟨z,hz⟩ := Y.translate s x
    rw [hz,map_add,Gram.left_inverse,Gram.adjoint_zero Y.j (Y.orth z),add_zero]
  exact he

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
include R in
theorem overlap_mem (g : G) (hg : A g = 1) : a g ∈ P := by
  apply (R.flag _).mpr
  intro u z
  exact ⟨u,z,by rw [plane,R.left,hg];rfl⟩

theorem overlap_delta {g : G} {s : S} (h : m g = η s) :
    W.smallInduce M hj R ψ s = ψ (smallLift R s) := by
  have he (z) : B (η s) (Y.l z) = Y.l z := by
    rw [← h,Y.split _ _ (Y.orth z)]
  have hx : (Gram.restriction Y.l (B (η s))).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change adjoint Y.l.toContinuousLinearMap (B (η s) (Y.l z)) = z
    rw [he,Gram.left_inverse]
  change (↑(|(planeEnd Y T (b (η s))).det| ^
    ((W.planeDatum M hj).exponent / 2)) : ℂ) * ψ (smallLift R s) = _
  rw [R.small_det]
  rw [ContinuousLinearMap.det,hx,LinearMap.det_id,abs_one,Real.one_rpow,Complex.ofReal_one,one_mul]

variable {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [UniformSpace V₁]
  {χ : G →* ℂ} (ρ : G → V₁ →L[ℂ] V₁)

def Genuine : Prop :=
  ∀ g (h : A g = 1), ∀ x, ψ ⟨a g,overlap_mem R g h⟩ • ρ g x = x

theorem small_compatible (hχ : ∀ g, ψ (diagonalLift R g) = χ g)
    (hρ : Genuine R ψ ρ) : Compatible m η (W.smallInduce M hj R ψ) χ ρ := by
  intro g s h x
  have hg := overlap_trivial (Y := Y) h
  have he : diagonalLift R g = (smallLift R s)*⟨a g,overlap_mem R g hg⟩ :=
    Subtype.ext (by
      change a g * b (m g) = b (η s) * a g
      rw [h,(R.commute g _).eq])
  rw [← hχ,he,map_mul,mul_smul,hρ g hg,W.overlap_delta M hj R ψ h]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
