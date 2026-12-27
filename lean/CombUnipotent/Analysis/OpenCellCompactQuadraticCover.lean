import CombUnipotent.Analysis.OpenCellCompactQuadraticDiagonal

/-! # Only the classical matrix image needs to be connected -/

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
open ContinuousLinearMap
variable (R : Diagonal Y P T a b)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)
variable [TopologicalSpace J] (hI : W.Image i b) (ht : IsProperMap T)

omit [TopologicalSpace J] in
theorem block_equal (g t : G) (h : A g = A t) :
    W.block M hj R (diagonalLift R g) = W.block M hj R (diagonalLift R t) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  rintro ⟨x,v,rfl⟩
  apply Subtype.ext
  apply congrArg (WithLp.toLp 2)
  change T (a g*b (m g)) (plane Y v.1 v.2) = T (a t*b (m t)) (plane Y v.1 v.2)
  rw [R.diagonal_matrix,R.diagonal_matrix,h]

include E hR hd hs R ht hI in
theorem quadratic_cover (hk : ∀ t : J, T t = 1 → t ^ 2 = 1)
    (hc : IsPreconnected (Set.range A)) (g : G) :
    ψ (diagonalLift R g) ^ 2 = 1 := by
  let S := W.siegel M hR hj hd hs R hI ht
  let φ : P →* ℂ := ψ*ψ
  have hn (p : P) (hp : S.T p = 1) : φ p = 1 := by
    change ψ p * ψ p = 1
    have hq : p*p = 1 := Subtype.ext (by
      rw [Subgroup.coe_mul,Subgroup.coe_one,← sq]
      exact hk _ (W.origin_kernel M hR hj hd hs R hI ht p hp))
    rw [← map_mul,hq,map_one]
  have : PreconnectedSpace (Set.range A) := isPreconnected_iff_preconnectedSpace.mp hc
  choose u hu using (fun z : Set.range A ↦ z.prop)
  let F := S.A ∘ diagonalLift R
  have hblock (t : G) : F t = W.block M hj R (diagonalLift R t) :=
    W.siegel_block M hR hj hd hs R hI ht _
  have he (t : G) : F (u ⟨A t,Set.mem_range_self _⟩) = F t := by
    rw [hblock,hblock]
    exact W.block_equal M hj R _ _ (hu _)
  have hf : Continuous (F ∘ u) := by
    simp_rw [show F = W.block M hj R ∘ diagonalLift R from funext hblock]
    apply W.block_cont_image M hj R
    exact continuous_subtypeVal.congr (fun z ↦ (hu z).symm)
  have hx : (F ∘ u) ⟨A 1,Set.mem_range_self _⟩ = (W.planeDatum M hj).eye := by
    rw [Function.comp_apply,he]
    unfold F
    rw [Function.comp_apply,map_one,S.A_one]
  rw [sq]
  apply S.scalar_trivial φ hn _ (W.origin_det M hR hj hd hs R hI ht g)
  have hz := S.scalar_connected (φ.prod S.absDet) E.central _ hf
    (fun z ↦ (S.topUnit (diagonalLift R (u z))).isUnit) _ hx ⟨A g,Set.mem_range_self _⟩
  rw [Function.comp_apply,he] at hz
  exact hz
end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
