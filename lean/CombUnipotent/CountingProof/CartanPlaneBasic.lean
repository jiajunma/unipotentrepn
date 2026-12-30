import CombUnipotent.CountingProof.ReplaceClassical
import CombUnipotent.CountingProof.StandardGroups
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.Projection

/-! # Projectors, subgroup stability and Witt bounds for Counting 6.10 -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

theorem projection_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    (X : Submodule ℂ V) :
  ∃ P : V →ₗ[ℂ] V, IsIdempotentElem P ∧ LinearMap.range P = X := by
  obtain ⟨Y, h⟩ := X.exists_isCompl
  exact ⟨X.projection Y h, Submodule.isIdempotentElem_projection h, Submodule.range_projection h⟩

theorem compressed_form {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : V →ₗ[ℂ] V) (B : V → V → ℂ) :
  (∀ x y, B (P x) (P y) = 0) ↔
        ∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.range P, B x y = 0 := by
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact h x y
  · exact fun h x y ↦ h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩

theorem stability_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : Subgroup (V ≃ₗ[ℂ] V)) (X : Submodule ℂ V) :
  (∀ g ∈ H, ∀ x ∈ X, g x ∈ X) ↔ H ≤ MulAction.stabilizer (V ≃ₗ[ℂ] V) X := by
  constructor
  · intro h g hg
    rw [Submodule.mem_stabilizer_submodule_iff_map_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h g hg x hx
    intro x hx
    exact ⟨(g⁻¹) x, h _ (H.inv_mem hg) _ hx, g.apply_symm_apply x⟩
  intro h g hg x hx
  have hm := h hg
  rw [Submodule.mem_stabilizer_submodule_iff_map_eq] at hm
  rw [← hm]
  exact ⟨x, hx, rfl⟩

theorem image_pullback {D G E : Type*} [Group D] [Group G] [Group E]
    (q : D →* G) (hq : Function.Surjective q) (π : G →* E) (H : Subgroup G) :
  (H.comap q).map (π.comp q) = H.map π := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨q x, hx, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, rfl⟩ := hq g
    exact ⟨x, hg, rfl⟩

theorem unitary_split_rank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : UnitaryData V) {k : ℕ} (hd : finrank ℂ V = k) :
  (∃ X : Submodule ℂ V, X ≤ A.form.perp X ∧ 2 * finrank ℂ X = k) ↔
        (A.form.indices ⊤).1 = (A.form.indices ⊤).2 := by
  subst k
  exact hermitianSplit_iff A.regular

theorem bilinear_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {s : Kind} (A : ClassicalData s V) (k : ℕ) :
  (∃ X : Submodule ℂ V, Isotropic A.space X ∧ finrank ℂ X = k) ↔
        k ≤ (A.form.indices ⊤).1 ∧ k ≤ (A.form.indices ⊤).2 ∧ (quaternionic s → k % 2 = 0) := by
  rw [Isotropic.exists_iff A.toFormSpace.rowType, A.toFormSpace.signature]

theorem extra_line {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : ClassicalData .B V) {k : ℕ} (hb : A.form.indices ⊤ = badIndices .B k) :
  ¬ SplitTest (.classical .B) A ∧ finrank ℂ V = 2 * k + 1 := by
  constructor
  · change ¬ (A.form.indices ⊤).1 = (A.form.indices ⊤).2
    simp [hb, badIndices]
  · simpa using (original_dim (s := .B) A hb)

theorem bad_witt {xs : DualPart} {s : Kind} (h : DualOrbit xs (BMSZ.Counting.root s)) :
  quaternionic (badKind s) → nb xs s % 2 = 0 := by
  have he : quaternionic (badKind s) = quaternionic s := by
    cases s <;> rfl
  rw [he]
  exact nb_even h

end BMSZ.Counting.Standard.CartanPlane
