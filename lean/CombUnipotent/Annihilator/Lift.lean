import CombUnipotent.Annihilator.Blocks

/-!
# Lifting a triangular set of vectors at one regular block

An injective map and a triangular spanning set in its target suffice.
The target can be a subspace of an infinite Grothendieck space.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {I J V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- A basis whose images under an injection are prescribed simple vectors. -/
def basisIn (b : Basis I ℂ U) (j : J ↪ I) (f : V →ₗ[ℂ] U)
    (hinj : Function.Injective f) (he : LinearMap.range f = basal b (Set.range j)) :
    Basis J ℂ V :=
  (Basis.span (b.linearIndependent.comp j j.injective)).map
    ((LinearEquiv.ofInjective f hinj).trans
      (LinearEquiv.ofEq _ _ (by rw [he,basal,Set.range_comp]))).symm

theorem basisIn_apply (b : Basis I ℂ U) (j : J ↪ I) (f : V →ₗ[ℂ] U)
    (hinj : Function.Injective f) (he : LinearMap.range f = basal b (Set.range j)) (k : J) :
    f (basisIn b j f hinj he k) = b (j k) := by
  let E := (LinearEquiv.ofInjective f hinj).trans
    (LinearEquiv.ofEq _ (Submodule.span ℂ (Set.range (b ∘ j))) (by rw [he,basal,Set.range_comp]))
  change (E ((Basis.span (b.linearIndependent.comp j j.injective)).map E.symm k)).val = _
  rw [Basis.map_apply,E.apply_symm_apply,Basis.span_apply]
  rfl

/-- Solve a unitriangular system by descending induction on its rank. -/
theorem triangular_span [Finite J] (S : Submodule ℂ (KGroup I)) (j : J → I)
    (r : J → ℕ) (a : J → List I) (ha : ∀ k, classOf (a k) ∈ S)
    (h : ∀ k, ∃ l : List I, (a k).Perm (j k :: l) ∧
      ∀ i ∈ l, ∃ u, r k < r u ∧ j u = i) :
    basal (irrBasis I) (Set.range j) ≤ S := by
  obtain ⟨m,hm⟩ := (Set.finite_range r).bddAbove
  have step (n : ℕ) (k : J) (hn : m ≤ n + r k) : irrBasis I (j k) ∈ S := by
    induction n generalizing k with
    | zero =>
      obtain ⟨l,hl,hh⟩ := h k
      have he : l = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        obtain ⟨u,hu,_⟩ := hh i hi
        have := hm (Set.mem_range_self u)
        omega
      have e := ha k
      rw [classOf,(hl.map _).sum_eq,he] at e
      simpa using e
    | succ n ih =>
      obtain ⟨l,hl,hh⟩ := h k
      have ht : classOf l ∈ S := by
        apply classOf_mem
        intro i hi
        obtain ⟨u,hu,rfl⟩ := hh i hi
        apply ih
        omega
      have e := ha k
      rw [classOf,(hl.map _).sum_eq,List.map_cons,List.sum_cons] at e
      exact (S.add_mem_iff_left ht).mp e
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨k,rfl⟩,rfl⟩
  exact step m k (Nat.le_add_right _ _)

/-- Once the lifted vectors span, the cardinality supplied by the original
basis makes the change of basis invertible. -/
theorem basis_of_span [Finite J] (b : Basis J ℂ V) (v : J → V)
    (hs : ∀ x, x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ a : Basis J ℂ V, ∀ i, a i = v i := by
  let e := b.constr ℂ v
  have he : Function.Surjective e := by
    intro x
    suffices Submodule.span ℂ (Set.range v) ≤ LinearMap.range e from this (hs x)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨b i,Basis.constr_basis ..⟩
  haveI := Module.Finite.of_basis b
  let E := LinearEquiv.ofBijective e ⟨LinearMap.injective_iff_surjective.mpr he,he⟩
  refine ⟨b.map E,fun i ↦ ?_⟩
  rw [Basis.map_apply]
  change b.constr ℂ v (b i) = v i
  rw [Basis.constr_basis]

end BMSZ.Counting.Continuation.AV
