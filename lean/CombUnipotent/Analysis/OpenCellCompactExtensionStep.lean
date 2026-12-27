import CombUnipotent.Analysis.OpenCellCompactExtensionDifferential

/-! # The first-order splitting for compact directions -/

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
variable {a v : Set (H → ℂ)} {d : ℝ → K}

/-- Only the first derivatives of the local factorization are used. -/
structure First (b : H →* J) (c : P →* ℂ) (i : K →* J)
    (a v : Set (H → ℂ)) (d : ℝ → K) where
  p : H → ℝ → P
  q : H → ℝ → H
  factor : ∀ h, ∀ᶠ t in 𝓝 0, b h * i (d t) = (p h t : J) * b (q h t)
  p₀ : ∀ h, p h 0 = 1
  q₀ : ∀ h, q h 0 = h
  character : ∃ g, Poly a g ∧ ∀ h, HasDerivAt (fun t ↦ c (p h t)) (g h) 0
  coeff : ∀ f ∈ a, ∃ g, Poly a g ∧ Differential q f g
  scalar : ∀ f ∈ v, ∃ g, Jet a v g ∧ Differential q f g

def step (P : Subgroup J) (b : H →* J) (i : K →* J) (u : J → ℂ) (d : ℝ → K) (x : J) :=
  if x ∈ cell P b then deriv (fun t ↦ u (x * i (d t))) 0 else 0

theorem Section.step_left (h : Section b c u) (x : J) (s : P) :
    step P b i u d (s*x) = c s * step P b i u d x := by
  simp only [step,stable,mul_assoc,h.left]
  split
  · exact deriv_const_mul_field _
  · rw [mul_zero]

theorem Section.step_section (h : Section b c u) :
    Section b c (step P b i u d) :=
  ⟨fun t x ↦ h.step_left x t,fun x hx ↦ by simp [step,hx]⟩

theorem First.derivative (A : First b c i a v d) (h : Section b c u)
    (hf : Jet a v (u ∘ b)) :
    ∃ g, Jet a v g ∧ ∀ x, HasDerivAt (fun t ↦ u (b x * i (d t))) (g x) 0 := by
  obtain ⟨g,hg,dg⟩ := A.character
  obtain ⟨f,hf,df⟩ := hf.derive A.q₀ A.coeff A.scalar
  refine ⟨_,(Jet.mul hg ‹Jet a v (u ∘ b)›).add hf,fun x ↦ ?_⟩
  have he : (fun t ↦ u (b x * i (d t))) =ᶠ[𝓝 0] (fun t ↦ c (A.p x t) * (u ∘ b) (A.q x t)) := by
    filter_upwards [A.factor x] with t ht
    rw [ht,h.left]; rfl
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  simpa only [A.p₀,A.q₀,map_one,one_mul] using! (dg x).mul (df x)

theorem First.step_jet (A : First b c i a v d) (h : Section b c u)
    (hf : Jet a v (u ∘ b)) : Jet a v (step P b i u d ∘ b) := by
  obtain ⟨g,hg,dg⟩ := A.derivative h hf
  refine (show step P b i u d ∘ b = g from ?_).symm ▸ hg
  funext x
  have hh : b x ∈ cell P b := ⟨1,x,by simp⟩
  simp only [Function.comp_apply,step,ite_eq_left hh,(dg x).deriv]

theorem First.inside (A : First b c i a v d) (h : Section b c u)
    (hf : Jet a v (u ∘ b)) {x : J} (hx : x ∈ cell P b) :
    HasDerivAt (fun t ↦ u (x * i (d t))) (step P b i u d x) 0 := by
  obtain ⟨g,hg,dg⟩ := A.derivative h hf
  obtain ⟨s,z,rfl⟩ := hx
  have hh : b z ∈ cell P b := ⟨1,z,by simp⟩
  rw [h.step_left]
  simp only [step,ite_eq_left hh,(dg z).deriv,mul_assoc,h.left]
  exact (dg z).const_mul _

end Extension
end Compact
end BMSZ.Analysis.OpenCell
