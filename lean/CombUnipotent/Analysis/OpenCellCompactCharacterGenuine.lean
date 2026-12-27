import CombUnipotent.Analysis.OpenCellCompactCharacterOverlap

/-! # Genuineness passes to the paired representation -/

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

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem Genuine.dual (hρ : Genuine R ψ ρ)
    (p : Pairing V₁ V₂) (hinv : ∀ g x y, p (ρ g x) (σ g y) = p x y)
    (hne : ∀ y z, (∀ x, p x y = p x z) → y = z) :
    Genuine R (reciprocal ψ) σ := by
  intro g hg y
  apply hne
  intro x
  let t : P := ⟨a g,overlap_mem R g hg⟩
  rw [map_smul,← hinv g x y]
  have he : p x (σ g y) = ψ t • p (ρ g x) (σ g y) := by
    rw [← LinearMap.map_smul₂]
    exact congrArg (fun z ↦ p z (σ g y)) (hρ g hg x).symm
  rw [he,smul_smul]
  have hi : reciprocal ψ t * ψ t = 1 := by
    change ψ t⁻¹ * ψ t = 1
    rw [← map_mul,inv_mul_cancel,map_one]
  rw [hi,one_smul]

theorem right_nondegenerate {Q₀ : Type*} [NormedAddCommGroup Q₀] [InnerProductSpace ℂ Q₀]
    (p : Pairing V₁ V₂) (u : V₁ →L[ℂ] Q₀) (v : V₂ →L⋆[ℂ] Q₀)
    (h : ∀ x y, p x y = ⟪v y,u x⟫_ℂ)
    (hdense : DenseRange u) (hi : Function.Injective v) :
    ∀ y z, (∀ x, p x y = p x z) → y = z := by
  intro y z h'
  apply hi
  apply ext_inner_right ℂ
  have e : (fun x ↦ ⟪v y,x⟫_ℂ) = (fun x ↦ ⟪v z,x⟫_ℂ) :=
    hdense.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (funext fun x ↦ (h x y).symm.trans ((h' x).trans (h x z)))
  exact fun w ↦ congrFun e w

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem Genuine.linear (R : Diagonal Y P T a b) (ψ : P →* ℂ) (hA : Function.Injective A)
    (h₁ : ∀ x, ρ 1 x = x) : Genuine R ψ ρ := by
  intro g hg x
  have h : g = 1 := hA (hg.trans (map_one A).symm)
  have he : (⟨a g,overlap_mem R g hg⟩ : P) = 1 := Subtype.ext ((congrArg a h).trans (map_one a))
  rw [he,map_one,one_smul,h,h₁]

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
