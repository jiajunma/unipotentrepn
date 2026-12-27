import CombUnipotent.Analysis.OpenCellCompactExtensionCoordinateJets

/-! # Agreement of invariant and ordinary compact-picture smoothness -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : H → ℂ}
open Asymptotics
variable [CompleteSpace E] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {R : H →* A}

theorem smooth_eq_ordinary (h : Product V u) (S : MatrixFrame R u) (hR : Continuous R)
    (hd : ∀ d ∈ V, Direction d) (ht : ∀ d ∈ V, ContDiff ℝ ∞ (R ∘ d)) :
    smooth V = ordinary u := by
  have hs := h.matrix ht
  obtain ⟨v,h0,hv,he⟩ := S.retract hR h.continuous h.zero hs.1
  ext f
  constructor
  · intro hf y
    rw [contDiff_infty]
    have hd' : ContDiff ℝ ∞ (R ∘ fun z ↦ y*u z) := by
      simp only [Function.comp_def,map_mul]
      exact contDiff_const.mul hs.1
    have hi' : ContDiff ℝ ∞ (fun z ↦ R (y*u z)⁻¹) := by
      simp only [mul_inv_rev,map_mul]
      exact hs.2.mul contDiff_const
    exact fun n ↦ h.regularity h0 hv he (continuous_const.mul h.continuous) hd' hi' (hf n)
  · intro hf
    exact ordinary_order hv he hf hR h.continuous hs.1 hd ht

end Extension
end Compact
end BMSZ.Analysis.OpenCell
