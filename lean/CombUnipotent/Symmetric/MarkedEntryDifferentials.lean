import CombUnipotent.Symmetric.MarkedEntryInverse

/-! # One complex linear form for the derivatives of a regular coefficient -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV

variable {A : SmoothGroup} {V : Type} [AddCommGroup V] [Module ℂ V]
  (g : A.G →* V ≃ₗ[ℂ] V) (T : A.lie → End ℂ V)

/-- The same linear form evaluates the differential on all real velocities. -/
def MatrixDifferential (f : (V ≃ₗ[ℂ] V) → ℂ) : Prop :=
  ∃ P : Dual ℂ (End ℂ V), ∀ X, A.Differential X (fun a ↦ f (g a)) (P (T X))

theorem matrix_differential_add {f k : (V ≃ₗ[ℂ] V) → ℂ}
    (hf : MatrixDifferential g T f) (hk : MatrixDifferential g T k) :
    MatrixDifferential g T (f + k) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hk
  exact ⟨P + Q, fun X ↦ complex_differential_add X (hP X) (hQ X)⟩

theorem matrix_differential_mul {f k : (V ≃ₗ[ℂ] V) → ℂ}
    (hf : MatrixDifferential g T f) (hk : MatrixDifferential g T k) :
    MatrixDifferential g T (f * k) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hk
  obtain ⟨R, hR⟩ := product_on_end P Q (f (g 1)) (k (g 1))
  refine ⟨R, fun X ↦ ?_⟩
  rw [hR]
  exact complex_differential_mul X (hP X) (hQ X)

variable [FiniteDimensional ℂ V] (h : EntryDifferentials g T)

include h in
theorem matrix_generator_differential (f : (V ≃ₗ[ℂ] V) → ℂ) (hf : f ∈ matrixGenerators V) :
    MatrixDifferential g T f := by
  obtain ⟨v, L, he⟩ := hf
  obtain ⟨P, hP⟩ := entry_on_end v L
  rcases he with rfl | rfl
  · refine ⟨P, fun X ↦ ?_⟩
    rw [hP]
    exact h X v L
  · refine ⟨-P, fun X ↦ ?_⟩
    rw [LinearMap.neg_apply, hP]
    exact inverse_entry_differential g T h X v L

include h in
theorem matrixAlgebra_differential (f : (V ≃ₗ[ℂ] V) → ℂ) (hf : f ∈ matrixAlgebra V) :
    MatrixDifferential g T f :=
  matrixAlgebra_induction (MatrixDifferential g T)
    (matrix_generator_differential g T h)
    (fun c ↦ ⟨0, fun X ↦ complex_differential_const X c⟩)
    (fun _ _ ↦ matrix_differential_add g T)
    (fun _ _ ↦ matrix_differential_mul g T) f hf

include h in
theorem regular_coefficient_differential {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (V ≃ₗ[ℂ] V) U) (hr : regularCoefficients ρ)
    (v : U) (L : Dual ℂ U) :
    ∃ P : Dual ℂ (End ℂ V), ∀ X,
      A.Differential X (fun a ↦ L (ρ (g a) v)) (P (T X)) :=
  matrixAlgebra_differential g T h _ (hr v L)

end BMSZ.Counting.Symmetric.Marked.Cartan
