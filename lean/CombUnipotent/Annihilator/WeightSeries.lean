import CombUnipotent.Annihilator.WeightLayer

/-! # Passing a Cartan weight through a filtration -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag
variable {ι : Type} {M : Fibre D.U} {b : Basis ι ℂ M.V} {ω : ι → B.Weight}
variable {N : Fibre D.U} {U V : Submodule ℂ M.V}

variable {τ : Type} {A : τ → Fibre D.U} {l : List τ}

theorem EigenBasis.occurrence {μ : B.Weight} (h : B.EigenBasis (M := M) b ω)
    (x : M.V) (hx : x ∈ B.spaceAt M μ) (hne : x ≠ 0) : ∃ i, ω i = μ := by
  have hn : b.repr x ≠ 0 := fun e ↦ hne (b.repr.injective (e.trans (map_zero _).symm))
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact ⟨i,h.label hx hi⟩

theorem series_occurrence (h : B.EigenBasis (M := M) b ω) (μ : B.Weight)
    (s : Series M A V l) (j : τ) (hj : j ∈ l) (x : (A j).V)
    (hx : x ∈ B.spaceAt (A j) μ) (hne : x ≠ 0) : ∃ i, ω i = μ := by
  induction s with
  | nil => simp at hj
  | add _ _ f ih =>
    rw [List.mem_append,List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact ih hj
    have hv' : x ∈ (layer μ f).range := by rwa [layer_range h μ f]
    obtain ⟨v,hv⟩ := hv'
    refine h.occurrence v.val v.prop.2 ?_
    intro e
    exact hne (hv.symm.trans (by rw [show v = 0 from Subtype.ext e,map_zero]))

theorem series_dimension (h : B.EigenBasis (M := M) b ω) (μ : B.Weight)
    (fd : FiniteDimensional ℂ (B.spaceAt M μ)) (s : Series M A V l) :
    (l.map fun i ↦ finrank ℂ (B.spaceAt (A i) μ)).sum =
      finrank ℂ (V ⊓ B.spaceAt M μ : Submodule ℂ M.V) := by
  induction s with
  | nil => rw [bot_inf_eq,finrank_bot]; rfl
  | add _ le f ih =>
    rw [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,ih,add_comm]
    exact layer_dimension h μ fd le f

end Flag
end BMSZ.Counting.Continuation.AV

