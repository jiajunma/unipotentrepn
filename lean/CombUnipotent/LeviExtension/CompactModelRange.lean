import CombUnipotent.LeviExtension.CompactModelOrbitTest

/-! # The space of compact representative functions for a chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open scoped Classical
open Analysis.OpenCell Analysis.OpenCell.Induction
open Analysis.StarExact.Decay

variable {G H S K E : Type} [Group G] [Group H] [Group S] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E]
    {i : K →* H} {ι : G →* H} {η : S →* H} {θ : S → ℂ}
    {π : G →* (E →L[ℂ] E)}

/-- Compact vector-valued coefficients satisfying the full overlap
law, in the right translation convention. -/
def chartModule (i : K →* H) (ι : G →* H) (η : S →* H)
    (θ : S → ℂ) (π : G →* (E →L[ℂ] E)) : Submodule ℂ (K → E) where
  carrier := {f | f ∈ compactCoefficients K E ∧
    ∀ g s k, ι g * η s = i k → ∀ x, f (k*x) = θ s • π g (f x)}
  zero_mem' := ⟨(compactCoefficients K E).zero_mem,by simp⟩
  add_mem' := by
    rintro f u ⟨hf,h⟩ ⟨hu,h'⟩
    refine ⟨(compactCoefficients K E).add_mem hf hu,?_⟩
    intro g s k he x
    simp only [Pi.add_apply,h g s k he,h' g s k he,map_add,smul_add]
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    refine ⟨(compactCoefficients K E).smul_mem c hf,?_⟩
    intro g s k he x
    change c • f (k*x) = θ s • π g (c • f x)
    rw [h g s k he,map_smul,smul_comm]

variable {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {R : K →* (W →L[ℂ] W)} {e : W →L[ℂ] E}

/-- Passing from an equality on compact types to the full compact
image also works for the zero translation span. -/
theorem realize_chartModule [SeparatingDual ℂ E]
    (a : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (T : K →* Module.End ℂ V), continuousTest T →
        typeImage R T e = chartWeights i ι η θ π T)
    {f : K → E} (hf : f ∈ chartModule i ι η θ π) :
    ∃ w : W, ∀ k, e (R k w) = f k := by
  have : FiniteDimensional ℂ (vectorOrbit f) := vectorOrbit_finite hf.1
  have h : (LinearMap.proj 1).comp (vectorOrbit f).subtype ∈ typeImage R (vectorAction f) e := by
    rw [a (vectorAction f) (vectorAction_continuous hf.1)]
    exact vectorOrbit_weight hf.2
  obtain ⟨p,hp,he⟩ := h
  let v : vectorOrbit f := ⟨f,vectorOrbit_mem f⟩
  refine ⟨p v,fun k ↦ ?_⟩
  rw [← hp,he]
  change f (1*k) = f k
  rw [one_mul]

end BMSZ.Theory.LeviExtension
