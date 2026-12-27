import CombUnipotent.Analysis.OpenCellCompactExtensionAlgebra

/-! # Closure under all iterated logarithmic derivatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H R : Type*} {y : R → H} {w : R → ℝ}
  {a : Set (H → ℂ)} {v : Set (H → ℂ)} {f g : H → ℂ}

variable [TopologicalSpace H]

theorem Poly.continuous (ha : ∀ f ∈ a, Continuous f) (hf : Poly a f) : Continuous f := by
  induction hf with
  | const _ => exact continuous_const
  | generator h => exact ha _ h
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'

theorem Jet.continuous (ha : ∀ f ∈ a, Continuous f) (hv : ∀ f ∈ v, Continuous f)
    (hf : Jet a v f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | section' h => exact hv _ h
  | add _ _ ih ih' => exact ih.add ih'
  | mul h _ ih => exact (h.continuous ha).mul ih

variable {q : H → ℝ → H}
def Differential (q : H → ℝ → H) (f g : H → ℂ) : Prop :=
  ∀ h, HasDerivAt (fun t ↦ f (q h t)) (g h) 0

omit [TopologicalSpace H] in
theorem Poly.derive (hq : ∀ h, q h 0 = h)
    (h : ∀ f ∈ a, ∃ g, Poly a g ∧ Differential q f g)
    (hf : Poly a f) : ∃ g, Poly a g ∧ Differential q f g := by
  induction hf with
  | const c => exact ⟨_,Poly.const 0,fun _ ↦ hasDerivAt_const _ _⟩
  | generator he => exact h _ he
  | add _ _ ih ih' =>
    obtain ⟨_,hx,dx⟩ := ih
    obtain ⟨_,hy,dy⟩ := ih'
    exact ⟨_,hx.add hy,fun k ↦ (dx k).add (dy k)⟩
  | mul h₁ h₂ ih ih' =>
    obtain ⟨_,hx,dx⟩ := ih
    obtain ⟨_,hy,dy⟩ := ih'
    exact ⟨_,(hx.mul h₂).add (h₁.mul hy),fun k ↦ by simpa only [hq] using! (dx k).mul (dy k)⟩

omit [TopologicalSpace H] in
theorem Jet.derive (hq : ∀ h, q h 0 = h)
    (h : ∀ f ∈ a, ∃ g, Poly a g ∧ Differential q f g)
    (j : ∀ f ∈ v, ∃ g, Jet a v g ∧ Differential q f g)
    (hf : Jet a v f) : ∃ g, Jet a v g ∧ Differential q f g := by
  induction hf with
  | zero => exact ⟨_,Jet.zero,fun _ ↦ hasDerivAt_const _ _⟩
  | section' he => exact j _ he
  | add _ _ ih ih' =>
    obtain ⟨_,hx,dx⟩ := ih
    obtain ⟨_,hy,dy⟩ := ih'
    exact ⟨_,hx.add hy,fun k ↦ (dx k).add (dy k)⟩
  | mul h₁ h₂ ih =>
    obtain ⟨_,hx,dx⟩ := h₁.derive hq h
    obtain ⟨_,hy,dy⟩ := ih
    exact ⟨_,(Jet.mul hx h₂).add (hy.mul h₁),fun k ↦ by simpa only [hq] using! (dx k).mul (dy k)⟩

end Extension
end Compact
end BMSZ.Analysis.OpenCell
