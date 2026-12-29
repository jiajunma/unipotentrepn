import CombUnipotent.Annihilator.ShiftExact

/-! # Generalized weight multiplicities along a composition series -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {M N : Fibre D.U} {U V : Submodule ℂ M.V}
  {ι : Type} {b : Basis ι ℂ N.V} {ω : ι → B.Weight}

/-- The quotient has diagonalizable Cartan action and finite weight
multiplicities. There is no semisimplicity assumption on extensions. -/
def DiscreteWeights (B : Flag D) (M : Fibre D.U) : Prop :=
  (∃ (ι : Type) (b : Basis ι ℂ M.V) (ω : ι → B.Weight), B.EigenBasis (M := M) b ω) ∧
    ∀ μ, FiniteDimensional ℂ (B.spaceAt M μ)

theorem general_series {I : Type} {A : I → Fibre D.U} {l : List I}
    (hf : B.CartanFinite M) (h : ∀ i, B.DiscreteWeights (A i)) (μ : B.Weight)
    (s : Series M A V l) :
    FiniteDimensional ℂ (V ⊓ B.general M μ : Submodule ℂ M.V) ∧
    finrank ℂ (V ⊓ B.general M μ : Submodule ℂ M.V) =
      (l.map fun i ↦ finrank ℂ (B.spaceAt (A i) μ)).sum := by
  induction s with
  | nil => rw [bot_inf_eq,finrank_bot]; exact ⟨inferInstance,rfl⟩
  | @add U V l i s le f ih =>
    obtain ⟨⟨ι,b,ω,hb⟩,hd⟩ := h i
    have hv := (unshift B f).dimension hf hb le μ (hd _) ih.1
    rw [sub_zero,ih.2] at hv
    rw [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    exact hv

end BMSZ.Counting.Continuation.AV.Flag
