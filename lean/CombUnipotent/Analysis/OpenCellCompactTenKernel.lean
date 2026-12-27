import CombUnipotent.Analysis.OpenCellCompactTenFamily

/-! # Cancellation at the central element on the diagonal -/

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
  (R : Diagonal Y P T a b)
open ContinuousLinearMap Cayley OneParam


section
variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [Monoid M] [TopologicalSpace M]
  {A : G →* M} {χ : G →* ℂ}

theorem sign_trivial (ha : IsClosedMap A) (hs : IsPreconnected (Set.range A))
    (hc : Continuous χ) (hχ : ∀ g, χ g ^ 2 = 1) (hk : ∀ g, A g = 1 → χ g = 1)
    (g : G) : χ g = 1 := by
  let s (c : ℂ) := A '' {x | χ x = c}
  have hs' (c : ℂ) : IsClosed (s c) := ha _ (isClosed_eq hc continuous_const)
  have h : Set.range A ⊆ s 1 ∪ s (-1) := by
    rintro _ ⟨x,rfl⟩
    rcases sq_eq_one_iff.mp (hχ x) with hx|hx
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr ⟨x,hx,rfl⟩
  rcases sq_eq_one_iff.mp (hχ g) with hg|hg
  · exact hg
  obtain ⟨_,_,⟨x,hx,rfl⟩,y,hy,he⟩ := isPreconnected_closed_iff.mp hs _ _
    (hs' 1) (hs' (-1)) h ⟨A 1,Set.mem_range_self _,1,map_one χ,rfl⟩
      ⟨A g,Set.mem_range_self _,g,hg,rfl⟩
  have hxy : A (x⁻¹*y) = 1 := by rw [map_mul,he,← map_mul,inv_mul_cancel,map_one]
  have hxy' : χ y = χ x := by rw [← mul_inv_cancel_left x y,map_mul,hk _ hxy,mul_one]
  exact absurd ((show χ y = -1 from hy).symm.trans (hxy'.trans hx)) (by norm_num)
end

include R in
omit [FiniteDimensional ℝ Z] in
theorem diagonal_kernel (h : DefiningType A T) (ha : Function.Injective a)
    (hb : Function.Injective b) (hm : Function.Injective m) {g : G} (hg : A g = 1) :
    diagonalLift R g = 1 := by
  have h₁ : T (a g) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [R.left,hg]
    rfl
  have h₂ : T (b (m g)) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [R.right,← extend_action Y,hg,← map_one A,extend_action,map_one,map_one]
    rfl
  by_cases hz : g = 1
  · rw [hz,map_one]
  cases h with
  | faithful hf => exact (hz (ha (hf (h₁.trans (map_one _).symm) |>.trans
      (map_one a).symm))).elim
  | metaplectic z hk =>
    have h₃ := (hk _ h₁).resolve_left (fun e ↦ hz (ha (e.trans (map_one _).symm)))
    have h₄ := (hk _ h₂).resolve_left (fun e ↦ hz (hm
      ((hb (e.trans (map_one _).symm)).trans (map_one _).symm)))
    apply Subtype.ext
    change a g * b (m g) = 1
    rw [h₄,← h₃,← sq,double_kernel z hk _ h₁]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
