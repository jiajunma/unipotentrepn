import CombUnipotent.Symmetric.MarkedRealSpan
import CombUnipotent.Symmetric.MarkedVelocityProduct
import CombUnipotent.Symmetric.MarkedVelocityBase
import CombUnipotent.Symmetric.MarkedVelocityCoefficients

/-! # The real tangent space and its intersection with the ambient real form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} {X Y : End ℂ V} {n : ℕ}

theorem Velocity.smul (h : Velocity ρ φ K X) (r : ℝ) : Velocity ρ φ K (r • X) := by
  rw [← IsScalarTower.algebraMap_smul ℂ]
  exact h.rescale r

variable [ContinuousMul G]

theorem Velocity.add (B : Basis (Fin n) ℂ V) (h : Velocity ρ φ K X) (k : Velocity ρ φ K Y) :
    Velocity ρ φ K (X + Y) := by
  obtain ⟨c, hc, hc₀, hcK, hφ, hX⟩ := h
  obtain ⟨d, hd, hd₀, hdK, hψ, hY⟩ := k
  obtain ⟨he, he₀, heK, hχ⟩ := product_curve hc hd hc₀ hd₀ hcK hdK hφ hψ
  exact ⟨_, he, he₀, heK, hχ, MatrixDerivative.product B hc₀ hd₀ hX hY⟩

def realTangent (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (K : Subgroup G)
    (B : Basis (Fin n) ℂ V) : Submodule ℝ (End ℂ V) where
  carrier := {X | Velocity ρ φ K X}
  zero_mem' := velocity_zero ρ φ K
  add_mem' := Velocity.add B
  smul_mem' r _ h := Velocity.smul h r

theorem mem_realTangent (B : Basis (Fin n) ℂ V) :
    X ∈ realTangent ρ φ K B ↔ Velocity ρ φ K X := Iff.rfl

theorem real_velocity_iff (B : Basis (Fin n) ℂ V) {R : LieSubalgebra ℝ (End ℂ V)}
    (hr : IsForm R) (hv : ∀ Z, Velocity ρ φ K Z → Z ∈ R) (hx : X ∈ R) :
    X ∈ complexTangent ρ φ K ↔ Velocity ρ φ K X :=
  span_real_iff (realTangent ρ φ K B) hv hr hx

end BMSZ.Counting.Symmetric.Marked.Cartan
