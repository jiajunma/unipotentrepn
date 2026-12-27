import CombUnipotent.Analysis.OpenCellCompactJetFirst

/-! # A common differential operator for a family of intertwiners -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {H E U I : Type*} [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [T2Space U] [FirstCountableTopology U] [CompleteSpace U]
  {ρ : H →* (E →L[ℂ] E)} {σ : H →* (U →L[ℂ] U)}
  {P : Set (ℝ → H)} {n : ℕ} {A : E →L[ℂ] E}

theorem Order.transfer (h : Order (generators ρ P) n A) (hw : WeakOn σ P)
    (f : I → E →L[ℂ] U) (he : ∀ x g y, f x (ρ g y) = σ g (f x y)) :
    ∃ T, Order (generators σ P) n T ∧ ∀ x y, f x (A y) = T (f x y) := by
  induction h with
  | id n => exact ⟨_,.id n,fun _ _ ↦ rfl⟩
  | @add n A B _ _ ih ih' =>
    obtain ⟨T,hT,h⟩ := ih
    obtain ⟨S,hS,h'⟩ := ih'
    refine ⟨_,.add hT hS,fun x y ↦ ?_⟩
    change f x (A y+B y) = T (f x y) + S (f x y)
    rw [map_add,h,h']
  | @smul n A c _ ih =>
    obtain ⟨T,hT,h⟩ := ih
    refine ⟨_,.smul c hT,fun x y ↦ ?_⟩
    change f x (c • A y) = c • T (f x y)
    rw [map_smul,h]
  | @step n A B ha _ ih =>
    obtain ⟨T,hT,h⟩ := ih
    obtain ⟨p,hp,hA⟩ := ha
    obtain ⟨S,hS⟩ := (hw p hp).derivative
    refine ⟨_,.step (A := S) ⟨p,hp,hS⟩ hT,fun x y ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← h]
    apply tendsto_nhds_unique (((f x).continuous.tendsto _).comp (hA (B y)))
    refine (hS (f x (B y))).congr (fun i ↦ ?_)
    simp only [delta,Function.comp_apply,map_smul,map_sub,he]


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
