import CombUnipotent.Symmetric.MarkedClassFamilies
import CombUnipotent.Symmetric.MarkedIndexFamily
import CombUnipotent.Symmetric.MarkedMonomialLie
import CombUnipotent.Symmetric.MarkedShiftDefinition

/-! # The lattice tensor character and the shifted functional on the entire coset -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.Frame
attribute [local instance 100] LieRing.ofAssociativeRing

theorem lattice_tensor_pull {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G]
    (ρ : G →* V ≃ₗ[ℂ] V) (b : (lattice B a).Q) (g : lineGroup B ρ) :
    tensorFactor B ρ a ((latticeEquiv B a).symm b) g = complexFactor B a ((latticeEquiv B a).symm b) (complexLift B ρ g) := by
  rfl

theorem lattice_tensor_derivative {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) (b : (lattice B a).Q)
    (H : diagonalLie B) :
    HasDerivAt (fun t : ℂ ↦ complexFactor B a ((latticeEquiv B a).symm b) (complexFrame B (complexRay (diagonalEquiv B H) t))) (b.val H) 0 := by
  obtain ⟨β, rfl⟩ := (latticeEquiv B a).surjective b
  rw [AddEquiv.symm_apply_apply, latticeEquiv_val]
  exact complexFactor_lattice a β B H

theorem lattice_tensor_add {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G]
    (ρ : G →* V ≃ₗ[ℂ] V) (b b' : (lattice B a).Q) :
    tensorFactor B ρ a ((latticeEquiv B a).symm (b + b')) = tensorFactor B ρ a ((latticeEquiv B a).symm b) * tensorFactor B ρ a ((latticeEquiv B a).symm b') := by
  rw [map_add, tensorFactor_add]

theorem lattice_tensor_zero {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G]
    (ρ : G →* V ≃ₗ[ℂ] V)  :
    tensorFactor B ρ a ((latticeEquiv B a).symm 0) = 1 := by
  rw [map_zero]
  apply MonoidHom.ext
  intro g
  rw [tensorFactor_apply]
  simp [monomial, arrange]

theorem coset_class_read {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) {G : Type} [Group G] (ρ : G →* V ≃ₗ[ℂ] V) (w : Fin n → ℤ)
    (Γ : (Fin n → ℤ) → IrrepClasses (lineGroup B ρ)) (ν : Fin n → ℤ) :
    Γ ((cosetChart B a w).symm (cosetChart B a w ν)) = Γ ν := by
  rw [Equiv.symm_apply_apply]

end BMSZ.Counting.Symmetric.Marked.Cartan
