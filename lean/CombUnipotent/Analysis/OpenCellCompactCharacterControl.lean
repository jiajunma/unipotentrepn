import CombUnipotent.Analysis.OpenCellCompactCharacterGenuine

/-! # The three scalar inputs of the target matrix model -/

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
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [UniformSpace V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [UniformSpace V₂]
    {ρ : G → V₁ →L[ℂ] V₁} {σ : G → V₂ →L[ℂ] V₂}
    {χ : G →* ℂ} {ψ} {R}
variable [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace J]
  [IsTopologicalGroup J]
  (ht : Continuous T) (hb : Continuous b) (hη : Continuous η)

structure Controlled (Y : Gram.Witt Q A B Z) (θ : S → ℂ)
    (χ : G →* ℂ) (ρ : G → V₁ →L[ℂ] V₁) (d : ℝ) : Prop where
  character : Continuous θ
  modulus : ∀ s, ‖θ s‖ = |(Gram.restriction Y.l (B (η s))).det| ^ d
  compatible : Compatible m η θ χ ρ

variable {E}
include ht hb hη in
omit [IsTopologicalGroup J] in
theorem controlled {ν : ℝ} (hν : W.HasExponent M hj R E ψ ν)
    {θ : S → ℂ} (hθ : ∀ s, W.induce M hj R ψ (smallLift R s) = θ s)
    (hψ : Continuous ψ) (hχ : ∀ g, ψ (diagonalLift R g) = χ g)
    (hρ : Genuine R ψ ρ) : Controlled Y θ χ ρ ((W.planeDatum M hj).exponent / 2 + ν/2) := by
  rw [show θ = W.smallInduce M hj R ψ from (funext hθ).symm]
  exact ⟨W.small_continuous M hj R ψ ht hb hη hψ,hν.small W M hj R,
    W.small_compatible M hj R ψ ρ hχ hρ⟩

include ht hb hη in
theorem controlled_dual {ν : ℝ} (hν : W.HasExponent M hj R E ψ ν)
    {θ' : S → ℂ} (hθ : ∀ s, W.induce M hj R (reciprocal ψ) (smallLift R s) = θ' s)
    (hψ : Continuous ψ) (hχ : ∀ g, ψ (diagonalLift R g) = χ g) (hquad : ∀ g, χ g ^ 2 = 1)
    (hρ : Genuine R ψ ρ) (p : Pairing V₁ V₂) (hinv : ∀ g x y, p (ρ g x) (σ g y) = p x y)
    {Q₀ : Type*} [NormedAddCommGroup Q₀] [InnerProductSpace ℂ Q₀]
    {u : V₁ →L[ℂ] Q₀} {v : V₂ →L⋆[ℂ] Q₀} (h : ∀ x y, p x y = ⟪v y,u x⟫_ℂ)
    (hdense : DenseRange u) (hi : Function.Injective v) :
    Controlled Y θ' χ σ ((W.planeDatum M hj).exponent / 2 + -ν/2) := by
  apply W.controlled M hj ht hb hη (hν.reciprocal W M hj R) hθ (hψ.comp continuous_inv)
    _ (hρ.dual p hinv (right_nondegenerate p u v h hdense hi))
  intro g
  rw [reciprocal_apply,hχ]
  exact inv_eq_of_mul_eq_one_right ((sq _).symm.trans (hquad g))

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
