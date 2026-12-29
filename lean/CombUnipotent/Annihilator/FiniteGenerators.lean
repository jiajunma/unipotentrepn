import CombUnipotent.Annihilator.Quotients

/-! # Finite-dimensional modules have a finite set of algebra generators
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

theorem generated_of_finite {R : Type} [Ring R] [Algebra ℂ R] (M : Fibre R) [FiniteDimensional ℂ M.V] :
  Generated M := by
  have hfg : Submodule.FG (⊤ : Submodule ℂ M.V) := Module.Finite.fg_top (R := ℂ) (M := M.V)
  obtain ⟨s, hs⟩ := hfg
  refine ⟨s, ?_⟩
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  intro v hv
  refine ⟨1, v, hv, ?_⟩
  rw [map_one]
  rfl

end BMSZ.Counting.Continuation.AV
