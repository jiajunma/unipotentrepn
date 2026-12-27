import CombUnipotent.Cartans.RealMatrixCentralizer
import CombUnipotent.Cartans.RealMatrixClassification

/-! # The standard diagonal families are self-centralizing in the real special orthogonal groups -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData Matrix
variable {I : Type} [Fintype I]

/-- Each diagonal belongs to the real special group, and every
element of that group commuting with the family is one of the diagonals. -/
def maximal (D : FormData I) (T : Set (I → ℂ)) : Prop :=
  (∀ z ∈ T, ∃ f : Vec I ≃ₗ[ℂ] Vec I, f ∈ D.space.realGroup ∧
    LinearMap.det f.toLinearMap = 1 ∧ ∀ x, f x = scales z x) ∧
  ∀ f : Vec I ≃ₗ[ℂ] Vec I, f ∈ D.space.realGroup → LinearMap.det f.toLinearMap = 1 →
    (centralizes f T ↔ ∃ z ∈ T, ∀ x, f x = scales z x)

attribute [local instance] oddDecidable
variable (t s r : ℕ) (A : Type) [DecidableEq A] [Fintype A]

theorem maximal_even : maximal (paired t s r A) (torus t s r A) := by
  constructor
  · intro z hz
    obtain ⟨hd,hf⟩ := (paired_group _).mp ((torus_iff z).mp hz)
    exact ⟨_,hf,action_det _ hd,diagonal_action (z := z)⟩
  · intro f hf _
    constructor
    · intro hc
      obtain ⟨z,hz⟩ := diagonal f (separate _ _ _ _) hc
      exact ⟨z,⟨reciprocal_of_isometry _ f hf hz,real_of_isometry _ f hf hz⟩,
        scale_of_diagonal f hz⟩
    · rintro ⟨_,_,he⟩
      exact centralizes_of_scale f _ he

theorem maximal_odd (pos : Bool) : maximal (odd t s r A pos) (augmented t s r A) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hd,hf⟩ := (odd_group pos _).mp ((torus_odd _ z).mpr hz)
    exact ⟨_,hf,action_det _ hd,fun x ↦ diagonal_action x _⟩
  · intro f hf hd
    constructor
    · intro hc
      obtain ⟨z,hz⟩ := diagonal f (separate_odd _ _ _ _) hc
      let w := fun i ↦ z (inl i)
      have hw : Torus w := ⟨fun i ↦ reciprocal_of_isometry _ f hf hz (inl i),
        fun i ↦ real_of_isometry _ f hf hz (inl i)⟩
      have dw : (Matrix.diagonal w).det = 1 := ((torus_iff _).mp hw).2.1
      have dz : (Matrix.diagonal z).det = 1 := by rw [← hz,matrixOf_det,hd]
      have h₀ : z (inr ()) = 1 := by
        rw [det_diagonal,Fintype.prod_sum_type] at dz
        rw [det_diagonal] at dw
        change (∏ i, w i) * (∏ u : Unit, z (inr u)) = 1 at dz
        simpa [dw] using dz
      have he : z = extend w := by
        funext i
        rcases i with i|u
        · rfl
        · exact h₀
      exact ⟨z,⟨w,hw,he⟩,scale_of_diagonal f hz⟩
    · rintro ⟨_,_,he⟩
      exact centralizes_of_scale f _ he

end BMSZ.Counting.RealMatrix.Change
