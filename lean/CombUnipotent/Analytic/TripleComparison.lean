import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Changes of Lie model for triples and their centralizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem map_triple_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (h e f : L) :
    Triple (A h) (A e) (A f) ↔ Triple h e f := by
  constructor
  · intro t
    have ht := map_triple A.symm.toLieHom t
    change Triple (A.symm (A h)) (A.symm (A e)) (A.symm (A f)) at ht
    simpa only [A.symm_apply_apply] using ht
  · intro t
    exact map_triple A.toLieHom t

theorem even_lie_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M) (h : L) :
    EvenWeights (A h) ↔ EvenWeights h := by
  constructor
  · exact fun he => pull_even A.toLieHom A.injective he
  · exact fun he => push_even_bijective A.toLieHom A.surjective he A.injective

theorem pull_minimal_rank {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    {x : L} (hx : MinimalCentralizer (A x))
    (dim : ∀ y : L, finrank ℂ (lieFix (A y)) = finrank ℂ (lieFix y)) :
    MinimalCentralizer x := by
  intro h e f t
  have h' := hx (A h) (A e) (A f) (map_triple A t)
  rw [dim x, dim e] at h'
  exact h'

theorem triple_reflect_embedding {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M]
    (A : L →ₗ⁅ℂ⁆ M) (hi : Function.Injective A) {h e f : L} (t : Triple (A h) (A e) (A f)) :
    Triple h e f := by
  change IsSl2Triple h e f ∨ (h = 0 ∧ e = 0 ∧ f = 0)
  change IsSl2Triple (A h) (A e) (A f) ∨ (A h = 0 ∧ A e = 0 ∧ A f = 0) at t
  rcases t with t | ⟨hh, he, hf⟩
  · refine Or.inl { h_ne_zero := ?_, lie_e_f := ?_, lie_h_e_nsmul := ?_, lie_h_f_nsmul := ?_ }
    · intro hzero
      apply t.h_ne_zero
      rw [hzero, map_zero]
    · apply hi
      rw [LieHom.map_lie A e f]
      exact t.lie_e_f
    · apply hi
      rw [LieHom.map_lie A h e, map_nsmul]
      exact t.lie_h_e_nsmul
    · apply hi
      rw [LieHom.map_lie A h f, map_neg, map_nsmul]
      exact t.lie_h_f_nsmul
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · apply hi
      rw [map_zero]
      exact hh
    · apply hi
      rw [map_zero]
      exact he
    · apply hi
      rw [map_zero]
      exact hf

theorem fix_map_equivalence {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (hi : Function.Injective A) (x : L) :
    Submodule.map A.toLinearMap (lieFix x) = LinearMap.range A.toLinearMap ⊓ lieFix (A x) := by
  rw [← fix_preimage A hi x, Submodule.map_comap_eq] <;> exact inf_comm _ _

theorem fix_push_dim {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ M] (hi : Function.Injective A) (x : L) :
    finrank ℂ (lieFix x) ≤ finrank ℂ (lieFix (A x)) := by
  rw [((lieFix x).equivMapOfInjective A.toLinearMap hi).finrank_eq]
  exact Submodule.finrank_mono (fix_image_inclusion A x)

theorem positive_push {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M) (h : L) :
    Submodule.map A.toLinearMap (Submodule.span ℂ (positive h)) ≤ Submodule.span ℂ (positive (A h)) := by
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v, ⟨j, hj, hv⟩, rfl⟩
  refine ⟨j, hj, ?_⟩
  change ⁅A h, A v⁆ = (j : ℂ) • A v
  rw [← A.map_lie, hv, map_smul]

theorem triple_kernel_propagation {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M]
    (A : L →ₗ⁅ℂ⁆ M) {h e f : L} (u : Triple h e f) :
    A h = 0 ↔ A e = 0 := by
  have ht := map_triple A u
  constructor
  · intro hh
    cases ht with
    | inl h1 => exact (h1.h_ne_zero hh).elim
    | inr h0 => exact h0.2.1
  · intro he
    exact (zero_orbit (map_triple A u) he).1

end BMSZ.Counting.Analytic
