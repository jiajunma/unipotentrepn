import CombUnipotent.Analysis.OpenCellCompactCanonicalCharacter

/-! # Canonical quotient and Jacobian multiplier for normalized plane characters -/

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
variable (M : Diagonal Y P T a b)
include M

omit [FiniteDimensional ℝ D] in
theorem closed [TopologicalSpace J] (ht : Continuous T) : IsClosed (P : Set J) := by
  have he : (P : Set J) = ⋂ x : U × Z, {t | T t (planeMap Y x) ∈ (planeMap Y).range} := by
    ext t
    change t ∈ P ↔ _
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,M.flag]
    constructor
    · intro h x
      obtain ⟨u,z,hu⟩ := h x.1 x.2
      exact ⟨(u,z),hu.symm⟩
    · intro h u z
      obtain ⟨x,hx⟩ := h (u,z)
      exact ⟨x.1,x.2,hx.symm⟩
  rw [he]
  exact isClosed_iInter fun x ↦ (planeMap Y).range.isClosed_of_finiteDimensional.preimage
    (ht.clm_apply continuous_const)

theorem det_ne (t : P) : (planeEnd Y T t).det ≠ 0 := by
  let R := Extension.planeAction M
  have h : (R t).toLinearMap.comp (R t⁻¹).toLinearMap = LinearMap.id := by
    change (R t * R t⁻¹).toLinearMap = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have e := congrArg LinearMap.det h
  rw [LinearMap.det_comp,LinearMap.det_id] at e
  exact left_ne_zero_of_mul_eq_one e

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace J] [IsTopologicalGroup J] {i : K →* J} {c₁ c₂ : P →* ℂ}

theorem canonical (ht : Continuous T) (hi : Continuous i)
    (h : ∀ x : J, ∃ t : P, ∃ k, x = t * i k)
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    {d₁ d₂ : ℝ} (hm₁ : ∀ t : P, ‖c₁ t‖ = |(planeEnd Y T t).det| ^ d₁)
    (hm₂ : ∀ t : P, ‖c₂ t‖ = |(planeEnd Y T t).det| ^ d₂)
    (hphase : ∀ t, c₁ t * c₂ t = (‖c₁ t * c₂ t‖ : ℂ)) :
    ∃ δ : J → ℝ≥0, Iwasawa.Flag P (Iwasawa.project P) i δ ∧
      (∀ t : P, c₁ t * c₂ t = (δ t : ℂ)) ∧
      ∀ t ∈ P, (δ t : ℝ) = |(planeEnd Y T t).det| ^ (d₁+d₂) := by
  obtain ⟨δ,hδ,he⟩ := Iwasawa.canonical (c := c₁*c₂) (M.closed ht) hi h (hc₁.mul hc₂)
  refine ⟨δ,hδ,fun t ↦ ?_,fun t h' ↦ ?_⟩
  · rw [he]
    exact hphase t
  · have hh : δ t = ‖c₁ ⟨t,h'⟩ * c₂ ⟨t,h'⟩‖₊ := he ⟨t,h'⟩
    rw [hh,coe_nnNorm,norm_mul,hm₁,hm₂,Real.rpow_add (abs_pos.mpr (M.det_ne ⟨t,h'⟩))]

end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
