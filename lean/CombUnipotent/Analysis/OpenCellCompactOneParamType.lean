import CombUnipotent.Analysis.OpenCellCompactOneParamCompact

/-! # Defining matrix alternatives for the normalized induction -/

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
open ContinuousLinearMap Cayley
variable [TopologicalSpace J] [IsTopologicalGroup J] [LocallyCompactSpace J]
  [SecondCountableTopology J] (hI : W.Image i b)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
  (ψ : P →* ℂ)

universe v

/-- The two matrix-group possibilities relevant to (7.13). For a double
cover only the downstairs action and the size of the matrix kernel enter. -/
inductive DefiningType (A : G →* (U →L[ℝ] U)) (T : J →* ((U × D) →L[ℝ] (U × D))) : Prop where
  | faithful (hf : Function.Injective T)
  | metaplectic (z : J) (hk : ∀ t, T t = 1 → t = 1 ∨ t = z)
      {V₁ : Type v} [AddCommGroup V₁] [Module ℂ V₁] (C : ClassicalSpace V₁)
      (hε : C.ε = -1) (hd₁ : C.d = -1) (e : V₁ ≃ₗ[ℝ] U)
      (π : G →* C.realGroup) (hπ : Function.Surjective π)
      (hA : ∀ g x, A g (e x) = e ((π g).val x))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [TopologicalSpace J]
  [IsTopologicalGroup J] [LocallyCompactSpace J] [SecondCountableTopology J] in
theorem DefiningType.finite (h : DefiningType A T) : {t | T t = 1}.Finite := by
  cases h with
  | faithful hf =>
    exact (Set.finite_singleton (1:J)).subset (fun t ht ↦ hf
      ((show T t = 1 from ht).trans (map_one _).symm))
  | metaplectic z hk =>
    exact ((Set.finite_singleton z).insert 1).subset (fun t ht ↦ hk t ht)

include E R hd hs hR hI in
theorem quadratic_type (hc : Continuous T) (h : DefiningType A T)
    {χ : G →* ℂ} (hχ : ∀ g, ψ (diagonalLift R g) = χ g) (g : G) : χ g ^ 2 = 1 := by
  rw [← hχ]
  cases h with
  | faithful hf => exact W.quadratic_faithful M hR hj hd hs R E ψ hI hc hf g
  | metaplectic z hk C hε h' e π hπ hA =>
    exact W.quadratic_metaplectic M hR hj hd hs R E ψ hI hc z hk C hε h' e π hπ hA g
end Forms
end Diagonal

variable {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]

theorem Direction.map (i : X →* Y) (hi : Continuous i) {d : ℝ → X} (hd : Direction d) :
    Direction (i ∘ d) := by
  exact ⟨hi.comp hd.cont,by rw [Function.comp_apply,hd.zero,map_one],
    by intro s t; rw [Function.comp_apply,hd.add,map_mul]; rfl⟩

theorem Direction.inverse [IsTopologicalGroup X] {d : ℝ → X} (hd : Direction d) :
    Direction (fun t ↦ (d t)⁻¹) := by
  exact ⟨hd.cont.inv,by rw [hd.zero,inv_one],
    by intro s t; rw [add_comm,hd.add,mul_inv_rev]⟩

end Compact
end BMSZ.Analysis.OpenCell
