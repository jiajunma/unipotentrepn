import CombUnipotent.Symmetric.MarkedMatrixVelocity
import CombUnipotent.Symmetric.MarkedLinearLie
import CombUnipotent.Symmetric.MarkedUnitaryLie
import CombUnipotent.Symmetric.MarkedMatrixTopology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Constant velocities and the Hermitian equation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

theorem velocity_zero {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (K : Subgroup G) :
    Velocity ρ φ K 0 := by
  refine ⟨fun _ => 1, continuous_const, rfl, ?_, differentiableAt_const _, ?_⟩
  · exact fun _ => K.one_mem
  · intro v ℓ
    rw [LinearMap.zero_apply, map_zero]
    exact hasDerivAt_const (0 : ℝ) (ℓ (ρ 1 v))

theorem MatrixDerivative.form_right {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : G →* V ≃ₗ[ℂ] V} {c : ℝ → G} {X : End ℂ V} (h : MatrixDerivative ρ c X)
    (Q : Orbit.Hermitian V) (u v : V) :
    HasDerivAt (fun t ↦ Q.B u (ρ (c t) v)) (Q.B u (X v)) 0 := by
  have h' := (h v (Q.left u)).star
  change HasDerivAt (fun t ↦ conj (Q.B (ρ (c t) v) u)) (conj (Q.B (X v) u)) 0 at h'
  simpa only [Q.herm] using h'

end BMSZ.Counting.Symmetric.Marked.Cartan
