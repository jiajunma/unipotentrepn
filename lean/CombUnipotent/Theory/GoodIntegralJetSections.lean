import CombUnipotent.Theory.GoodIntegralJetOperator

/-! # Pointwise derivatives of vector and scalar sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
open Derivative

variable {G H E F : Type*} [Group G] [Group H] [TopologicalSpace H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} (M : Induction.Model H H F W χ ρ)

/-- Differentiating a vector section pointwise gives another vector section.
No continuity of this operation or smoothness in a function space is imposed. -/
def VectorDerivatives : Prop :=
  ∀ d : ℝ → H, Direction d → ∀ w : W, ∃ v : W, ∀ y (l : E →L[ℂ] ℂ),
    HasDerivAt (fun t ↦ l (M.fib.ev y (M.R (d t) w))) (l (M.fib.ev y v)) 0

omit [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F] in
theorem VectorDerivatives.generator (h : VectorDerivatives M) (d : ℝ → H) (hd : Direction d) :
    ∃ D : W →L[ℂ] W, ∀ w y (l : E →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ l (M.fib.ev y (M.R (d t) w))) (l (M.fib.ev y (D w))) 0 := by
  have := SectionTen.Moment.separating (X := E)
  let e := fun p : H × (E →L[ℂ] ℂ) ↦ p.2.comp (M.fib.ev p.1)
  have he : ∀ x y, (∀ i, e i x = e i y) → x = y := by
    intro x y hx
    apply M.fib.separate
    intro z
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    exact hx (z,l)
  obtain ⟨D,hD⟩ := point_derivative e he (M.R ∘ d) (by
    intro w
    obtain ⟨v,hv⟩ := h d hd w
    exact ⟨v,fun p ↦ hv _ _⟩)
  exact ⟨D,fun w y l ↦ hD w (y,l)⟩

theorem infinitesimal_operator {S : H →* (F →L[ℂ] F)} (h : InfinitesimalAction S)
    (d : ℝ → H) (hd : Direction d) :
    ∃ A : F →L[ℂ] F, Diff S d A ∧ ∀ f (l : F →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ l (S (d t) f)) (l (A f)) 0 := by
  obtain ⟨A,hA⟩ := (h.weak d hd).derivative
  refine ⟨A,hA,fun f l ↦ ?_⟩
  obtain ⟨z,hz⟩ := h d hd f
  have ht : Tendsto (delta (fun t ↦ l (S (d t) f))) atTop (𝓝 (l (A f))) := by
    refine ((l.continuous.tendsto _).comp (hA f)).congr (fun n ↦ ?_)
    simp only [Function.comp_def,delta,map_smul,map_sub]
  rw [tendsto_nhds_unique ht (quotient_limit (hz l))]
  exact hz l

end Directional

end BMSZ.Theory.GoodIntegral
