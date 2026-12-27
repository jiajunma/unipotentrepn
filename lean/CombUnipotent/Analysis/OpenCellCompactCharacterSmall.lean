import CombUnipotent.Analysis.OpenCellCompactCharacterTheorem

/-! # The small subgroup and the bare character in (7.12) -/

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

def smallLift : S →* P where
  toFun s := ⟨b (η s),R.small s⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by simp)

def smallInduce : S →* ℂ := (W.induce M hj R ψ).comp (smallLift R)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z] in
theorem small_law (χ₀ : S →* ℂ)
    (hR₀ : ∀ s, η s ∈ Q.R → ψ (smallLift R s) = χ₀ s)
    (hN₀ : ∀ n ∈ Q.N, ∃ s, η s = n ∧ ψ (smallLift R s) = 1 ∧ χ₀ s = 1)
    (s : S) : ψ (smallLift R s) = χ₀ s := by
  obtain ⟨r,hr,n,hn,e⟩ := (Q.subgroup _).mp ⟨s,rfl⟩
  obtain ⟨y,hy,hp,hq⟩ := hN₀ n hn
  have h : η (s*y⁻¹) = r := by rw [map_mul,map_inv,hy,e,mul_inv_cancel_right]
  calc
    _ = ψ (smallLift R (s*y⁻¹*y)) := by rw [inv_mul_cancel_right]
    _ = χ₀ (s*y⁻¹*y) := by rw [map_mul,map_mul ψ,map_mul χ₀,hp,hq,hR₀ _ (h.symm ▸ hr)]
    _ = _ := by rw [inv_mul_cancel_right]

theorem small_continuous [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace J]
    (ht : Continuous T) (hb : Continuous b) (hη : Continuous η) (hψ : Continuous ψ) :
    Continuous (W.smallInduce M hj R ψ) :=
  (W.induce_continuous M hj R ht hψ).comp
    (show Continuous (smallLift R) from (hb.comp hη).subtype_mk _)

variable {E ψ}

theorem HasExponent.small {ν : ℝ} (h : W.HasExponent M hj R E ψ ν) (s : S) :
    ‖W.smallInduce M hj R ψ s‖ = |(Gram.restriction Y.l (B (η s))).det| ^
      ((W.planeDatum M hj).exponent / 2 + ν/2) := by
  rw [← R.small_det]
  exact h.induced W M hj R (smallLift R s)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
