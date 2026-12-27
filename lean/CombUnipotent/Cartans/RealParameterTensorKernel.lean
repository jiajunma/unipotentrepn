import CombUnipotent.Cartans.RealParameterAnnihilator

/-! # Tensoring kernels and multiplying the composition factors -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

variable {R : Type} [Ring R] [Algebra ℂ R]

namespace Fibre

/-- A basis of the finite-dimensional tensor factor writes the enveloping algebra
action as an array of elements of the enveloping algebra, independent of the module. -/
structure Tensor {ι : Type} [Fintype ι] [DecidableEq ι]
    (Δ : R →ₐ[ℂ] Matrix ι ι R) (M T : Fibre R) where
  e : T.V ≃ₗ[ℂ] (ι → M.V)
  action (r : R) (v : T.V) (i : ι) :
    e (T.d r v) i = ∑ j, M.d (Δ r i j) (e v j)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Δ : R →ₐ[ℂ] Matrix ι ι R} {M N T U : Fibre R}

theorem Tensor.entries (h : Tensor Δ M T) (r : R) :
    r ∈ T.ann ↔ ∀ i j, Δ r i j ∈ M.ann := by
  constructor
  · intro hr i j
    apply mem.mpr
    intro x
    have e := h.action r (h.e.symm (Pi.single j x)) i
    rw [mem.mp hr,map_zero,h.e.apply_symm_apply] at e
    simpa [Pi.single_apply,apply_ite] using e.symm
  · intro hr
    apply mem.mpr
    intro v
    apply h.e.injective
    ext i
    rw [h.action,map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ mem.mp (hr i j) _

theorem Tensor.same (h : Tensor Δ M T) (k : Tensor Δ N U) (e : M.ann = N.ann) :
    T.ann = U.ann := by
  ext r
  rw [h.entries,k.entries,e]

end Fibre

/-- Layers listed from the socle upwards. Each recorded ideal annihilates
the corresponding subquotient. -/
inductive Layers (M : Fibre R) : Submodule ℂ M.V → List (TwoSidedIdeal R) → Prop
  | nil : Layers M ⊥ []
  | add {U V : Submodule ℂ M.V} {L : List (TwoSidedIdeal R)} {I : TwoSidedIdeal R}
      (prev : Layers M U L) (le : U ≤ V) (kills : ∀ a ∈ I, ∀ v ∈ V, M.d a v ∈ U) :
      Layers M V (L ++ [I])

theorem Layers.kills {M : Fibre R} {V : Submodule ℂ M.V} {L : List (TwoSidedIdeal R)}
    (h : Layers M V L) :
    ∀ a ∈ (L.map fun I : TwoSidedIdeal R ↦ (I : Set R)).prod, ∀ v ∈ V, M.d a v = 0 := by
  induction h with
  | nil =>
    intro a _ v hv
    rw [Submodule.mem_bot] at hv
    rw [hv,map_zero]
  | @add U V L I prev le kills ih =>
    intro a ha v hv
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul]
    exact ih b hb _ (kills c hc v hv)

theorem Layers.ann {M : Fibre R} {L : List (TwoSidedIdeal R)} (h : Layers M ⊤ L) :
    product L ≤ M.ann :=
  TwoSidedIdeal.span_le.mpr fun a ha ↦ mem.mpr fun v ↦ h.kills a ha v Submodule.mem_top

end BMSZ.Counting.Continuation.Wall
