import CombUnipotent.Cartans.RealParameterTensorKernel

/-! # Actual subquotients in the two tensor products at a wall -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R}

/-- A subquotient of the differentiated module via an equivariant map. -/
structure Factor (M N : Fibre R) (U V : Submodule ℂ M.V) where
  stable (a : R) (v : V) : M.d a v ∈ V
  q : V →ₗ[ℂ] N.V
  surj : Function.Surjective q
  kernel (v : V) : q v = 0 ↔ v.val ∈ U
  action (a : R) (v : V) : q ⟨M.d a v,stable a v⟩ = N.d a (q v)

variable {U V : Submodule ℂ M.V}

theorem Factor.ann (f : Factor M N U V) : M.ann ≤ N.ann := by
  intro a ha
  refine mem.mpr fun x ↦ ?_
  obtain ⟨v,rfl⟩ := f.surj x
  rw [← f.action]
  exact (f.kernel _).mpr (by change M.d a v ∈ U; rw [mem.mp ha]; exact U.zero_mem)

theorem Factor.kills (f : Factor M N U V) (a : R) (ha : a ∈ N.ann) (v : M.V) (hv : v ∈ V) :
    M.d a v ∈ U := by
  apply (f.kernel ⟨M.d a v,f.stable a ⟨v,hv⟩⟩).mp
  exact (f.action a ⟨v,hv⟩).trans (mem.mp ha _)

/-- An indexed finite filtration by specified modules. -/
inductive Series {ι : Type} (M : Fibre R) (A : ι → Fibre R) : Submodule ℂ M.V → List ι → Prop
  | nil : Series M A ⊥ []
  | add {U V : Submodule ℂ M.V} {L : List ι} {i : ι}
      (prev : Series M A U L) (le : U ≤ V) (layer : Factor M (A i) U V) :
      Series M A V (L ++ [i])

variable {ι : Type} {A : ι → Fibre R} {L : List ι}

theorem Series.layers (h : Series M A V L) : Layers M V (L.map fun i ↦ (A i).ann) := by
  induction h with
  | nil => exact .nil
  | add _ le f ih =>
    rw [List.map_append,List.map_singleton]
    exact .add ih le f.kills

theorem Series.lower (h : Series M A V L) (i : ι) (hi : i ∈ L) : M.ann ≤ (A i).ann := by
  induction h with
  | nil => simp at hi
  | add _ _ f ih =>
    rw [List.mem_append,List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact ih hi
    · exact f.ann

theorem Series.upper (h : Series M A ⊤ L) (s : N.Simple) (hle : M.ann ≤ N.ann) :
    ∃ i ∈ L, (A i).ann ≤ N.ann := by
  obtain ⟨I,hI,u⟩ := prime_product N s _ (h.layers.ann.trans hle)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hI
  exact ⟨i,hi,u⟩

end BMSZ.Counting.Continuation.Wall
