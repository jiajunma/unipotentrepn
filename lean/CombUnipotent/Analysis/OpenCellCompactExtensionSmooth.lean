import CombUnipotent.Analysis.OpenCellCompactExtensionStep

/-! # All compact derivatives are zero extensions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {J H : Type*} [Group J] [Group H] {P : Subgroup J} {b : H →* J}
variable {K R : Type*} [Group K] {i : K →* J} {y : R → H} {w : R → ℝ}
  {c : P →* ℂ} {u : J → ℂ} {f : H → ℂ}
variable [TopologicalSpace R] [TopologicalSpace J] [TopologicalSpace K] [TopologicalSpace H]
  [IsTopologicalGroup J] [IsTopologicalGroup H] [CompactSpace K] [T2Space K]
  [BaireSpace J] [T2Space J] [SigmaCompactSpace P] [SigmaCompactSpace H]
  [IsTopologicalGroup K]
  {a v : Set (H → ℂ)} {Z : Set (ℝ → K)}

/-- Recursively test smoothness by invariant derivatives along a frame. -/
def order (Z : Set (ℝ → K)) (f : K → ℂ) : ℕ → Prop
  | 0 => Continuous f
  | n+1 => Continuous f ∧ ∀ d ∈ Z, ∃ g, order Z g n ∧
      ∀ k, HasDerivAt (fun t ↦ f (k*d t)) (g k) 0

def smooth (Z : Set (ℝ → K)) : Set C(K,ℂ) := {f | ∀ n, order Z f n}

structure Frame (b : H →* J) (c : P →* ℂ) (i : K →* J) (y : R → H) (w : R → ℝ)
    (a v : Set (H → ℂ)) (Z : Set (ℝ → K)) extends Atlas b c i y w where
  directions : ∀ d ∈ Z, Direction d
  factor : ∀ d ∈ Z, Nonempty (First b c i a v d)
  coeff : ∀ f ∈ a, Continuous f
  growth_coeff : ∀ f ∈ a, Grows y w f
  scalar : ∀ f ∈ v, Continuous f
  decay : ∀ f ∈ v, Fast y w f

variable (A : Frame b c i y w a v Z)
include A

omit [IsTopologicalGroup K] in
theorem Frame.continuous (h : Section b c u) (hf : Jet a v (u ∘ b)) :
    Continuous (u ∘ i) :=
  A.toAtlas.continuous h (hf.fast A.one A.growth_coeff A.decay)
    (hf.continuous A.coeff A.scalar)

theorem Frame.derivative (h : Section b c u) (hf : Jet a v (u ∘ b))
    {d} (hd : d ∈ Z) (k : K) :
    HasDerivAt (fun t ↦ (u ∘ i) (k*d t)) (step P b i u d (i k)) 0 := by
  obtain ⟨D⟩ := A.factor d hd
  have h' := h.step_section (d := d) (i := i)
  have hf' := D.step_jet h hf
  have h₀ := A.directions d hd
  have hi (l : K) (hl : i l ∈ cell P b) :
      HasDerivAt (fun t ↦ (u ∘ i) (l*d t)) (step P b i u d (i l)) 0 := by
    simpa only [Function.comp_apply,map_mul] using D.inside h hf hl
  by_cases hk : i k ∈ cell P b
  · exact hi _ hk
  rw [h'.outside _ hk]
  have ht : Continuous (fun t ↦ k*d t) := continuous_const.mul h₀.cont
  refine across ((A.continuous h hf).comp ht) ((A.continuous h' hf').comp ht).continuousAt
    ?_ ?_ ?_
  · simpa only [Function.comp_apply,h₀.zero,mul_one] using h.outside _ hk
  · simpa only [Function.comp_apply,h₀.zero,mul_one] using h'.outside _ hk
  intro t hn
  have hm : i (k*d t) ∈ cell P b := by
    by_contra hh
    exact hn (h.outside _ hh)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_apply,h₀.zero,h₀.add,mul_one,zero_add,mul_assoc] using!
    (hi _ hm).tendsto_slope_zero

theorem Frame.smooth (h : Section b c u) (hf : Jet a v (u ∘ b)) (n : ℕ) :
    order Z (u ∘ i) n := by
  induction n generalizing u with
  | zero => exact A.continuous h hf
  | succ n ih =>
    rw [order]
    refine ⟨A.continuous h hf,fun d hd ↦ ?_⟩
    obtain ⟨D⟩ := A.factor d hd
    exact ⟨_,ih h.step_section (D.step_jet h hf),A.derivative h hf hd⟩

end Extension
end Compact
end BMSZ.Analysis.OpenCell
