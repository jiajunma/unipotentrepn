import CombUnipotent.Symmetric.MarkedAxisPeriod

/-! # A period detects a diagonal entry even for a nonsplit triangular action -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped Real

variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem triangular_eigenvalue {m : ℕ} (b : Basis (Fin m) ℂ U)
    (D : End ℂ U) (w : Fin m → ℂ)
    (hw : ∀ i, D (b i) - w i • b i ∈ Submodule.span ℂ (b '' {j | j < i})) (i : Fin m) :
    ∃ v : U, v ≠ 0 ∧ D v = w i • v := by
  letI : FiniteDimensional ℂ U := Module.Finite.of_basis b
  apply eigenvector_of_kernel D (w i)
  exact kernel_of_drop (Submodule.span ℂ (b '' {j | j < i}))
    (D - w i • LinearMap.id) (lower_span_stable b i D w hw)
    (b i) (outside_lower_span b i) (hw i)

theorem periodic_eigenvalue {G : Type} [Group G] (ρ : Representation ℂ G U)
    (p : ℂ → G) (hp : ∀ z t, p (z + t) = p z * p t) (h0 : p 0 = 1)
    (hper : p (2 * π * Complex.I) = 1)
    (D : End ℂ U) (hd : ∀ v (L : Dual ℂ U),
      HasDerivAt (fun t : ℂ ↦ L (ρ (p t) v)) (L (D v)) 0)
    (u : ℂ) (v : U) (hv : v ≠ 0) (he : D v = u • v) :
    ∃ k : ℤ, u = (k : ℂ) := by
  obtain ⟨L, hL⟩ := dual_value_one v hv
  apply integral_rate (fun z ↦ L (ρ (p z) v)) u
  · simp [h0, hL]
  · intro z
    have hz := coefficient_translate ρ p hp D hd v L z
    rw [he, map_smul, map_smul, smul_eq_mul, mul_comm u] at hz
    exact hz
  · simp [hper, hL]

end BMSZ.Counting.Symmetric.Marked.Cartan
