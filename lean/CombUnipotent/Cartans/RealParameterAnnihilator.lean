import CombUnipotent.Theory.PrimitiveKernel

/-! # The prime ideal step in Counting, Lemma 4.8 -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The differentiated action on a module. No finite dimensionality is imposed. -/
structure Fibre (R : Type) [Ring R] [Algebra ℂ R] where
  V : Type
  [add : AddCommGroup V]
  [scalar : Module ℂ V]
  d : R →ₐ[ℂ] Module.End ℂ V

attribute [instance] Fibre.add Fibre.scalar

namespace Fibre

variable (M : Fibre R)

abbrev ann : TwoSidedIdeal R := ideal M.d

/-- Simplicity of the highest weight module used to test a primitive ideal. -/
def Simple : Prop :=
  Nontrivial M.V ∧ ∀ U : Submodule ℂ M.V,
    (∀ a : R, ∀ v ∈ U, M.d a v ∈ U) → U = ⊥ ∨ U = ⊤

theorem block_stable (I : TwoSidedIdeal R) (a : R) (v : M.V) (hv : v ∈ block M.d I) :
    M.d a v ∈ block M.d I := by
  intro b hb
  have h := block_mem.mp hv (b * a) (I.mul_mem_right _ _ hb)
  rw [map_mul] at h
  exact h

theorem prime_step (h : M.Simple) {I : TwoSidedIdeal R} {S : Set R}
    (hle : (I : Set R) * S ⊆ M.ann) : I ≤ M.ann ∨ S ⊆ M.ann := by
  rcases h.2 _ (M.block_stable I) with h₀ | h₁
  · refine Or.inr fun a ha ↦ mem.mpr fun v ↦ ?_
    have hv : M.d a v ∈ block M.d I := by
      intro b hb
      have e := mem.mp (hle (Set.mem_mul.mpr ⟨b,hb,a,ha,rfl⟩)) v
      rw [map_mul] at e
      exact e
    rwa [h₀,Submodule.mem_bot] at hv
  · exact Or.inl (block_top.mp h₁)

end Fibre

/-- Ordered product of two-sided ideals, including the empty product. -/
def product (L : List (TwoSidedIdeal R)) : TwoSidedIdeal R :=
  TwoSidedIdeal.span (L.map fun I : TwoSidedIdeal R ↦ (I : Set R)).prod

theorem prime_product (M : Fibre R) (h : M.Simple) (L : List (TwoSidedIdeal R))
    (hle : product L ≤ M.ann) : ∃ I ∈ L, I ≤ M.ann := by
  induction L with
  | nil =>
    obtain ⟨x,hx⟩ := @exists_ne _ h.1 (0 : M.V)
    have e := mem.mp (hle (TwoSidedIdeal.subset_span (Set.mem_one.mpr rfl))) x
    rw [map_one] at e
    exact (hx e).elim
  | cons I L ih =>
    rw [product,TwoSidedIdeal.span_le,List.map_cons,List.prod_cons] at hle
    rcases M.prime_step h hle with hi | ht
    · exact ⟨I,List.mem_cons_self,hi⟩
    obtain ⟨J,hJ,hJ'⟩ := ih (TwoSidedIdeal.span_le.mpr ht)
    exact ⟨J,List.mem_cons_of_mem _ hJ,hJ'⟩

theorem exclude_other {I : TwoSidedIdeal R} (M : Fibre R) (h : M.Simple) {z : R} {a b : ℂ}
    (hz : z - a • (1 : R) ∈ I) (hM : ∀ v, M.d z v = b • v)
    (hab : a ≠ b) : ¬ I ≤ M.ann := by
  intro hle
  obtain ⟨x,hx⟩ := @exists_ne _ h.1 (0 : M.V)
  have e := mem.mp (hle hz) x
  rw [map_sub,map_smul,map_one,LinearMap.sub_apply,LinearMap.smul_apply,hM] at e
  change b • x - a • x = 0 at e
  rw [← sub_smul,smul_eq_zero] at e
  exact e.elim (fun e' ↦ hab (sub_eq_zero.mp e').symm) hx

end BMSZ.Counting.Continuation.Wall
