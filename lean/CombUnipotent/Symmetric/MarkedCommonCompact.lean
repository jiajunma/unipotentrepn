import CombUnipotent.Symmetric.MarkedRootVector
import CombUnipotent.Symmetric.MarkedMatrixVelocity

/-! # The common compact subgroup test in Counting §4.1 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  {n : ℕ} (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (B : Basis (Fin n) ℂ V)

/-- The zero vector belongs to every tangent subspace. Test the nonzero
vectors for each of the two opposite roots against the same subgroup. -/
def commonCompact (α : Dual ℂ (diagonalLie B)) : Prop :=
  ∃ K : Subgroup G, IsCompact (K : Set G) ∧
    (∀ f, RootVector B α f → f ∈ complexTangent ρ φ K) ∧
    (∀ f, RootVector B (-α) f → f ∈ complexTangent ρ φ K)

theorem commonCompact_iff {i j : Fin n} (hij : i ≠ j) :
    commonCompact ρ φ B (root B i j) ↔
      ∃ K : Subgroup G, IsCompact (K : Set G) ∧
        matrixUnit B i j ∈ complexTangent ρ φ K ∧ matrixUnit B j i ∈ complexTangent ρ φ K := by
  rw [commonCompact, root_neg]
  constructor
  · rintro ⟨K, hk, hf, hg⟩
    exact ⟨K, hk, hf _ (matrixUnit_root B i j), hg _ (matrixUnit_root B j i)⟩
  · rintro ⟨K, hk, hi, hj⟩
    refine ⟨K, hk, fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨c, _, rfl⟩ := (root_vector_iff B hij f).mp hf
      exact Submodule.smul_mem _ c hi
    · obtain ⟨c, _, rfl⟩ := (root_vector_iff B hij.symm f).mp hf
      exact Submodule.smul_mem _ c hj

end BMSZ.Counting.Symmetric.Marked.Cartan
