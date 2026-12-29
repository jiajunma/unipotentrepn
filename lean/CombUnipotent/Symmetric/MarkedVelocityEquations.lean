import CombUnipotent.Symmetric.MarkedVelocityProduct
import CombUnipotent.Symmetric.MarkedVelocityBase
import CombUnipotent.Symmetric.MarkedVelocityCoefficients

/-! # Derivatives of the real, quaternionic and unitary equations -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {ρ : G →* V ≃ₗ[ℂ] V} {c : ℝ → G} {X : End ℂ V}

theorem MatrixDerivative.intertwine (B : Basis (Fin n) ℂ V) (h : MatrixDerivative ρ c X)
    (J : V →ₗ⋆[ℂ] V) (hc : ∀ t v, J (ρ (c t) v) = ρ (c t) (J v)) :
    Intertwines J J X := by
  intro v
  exact B.repr.injective (Finsupp.ext fun i ↦ h.intertwine_apply J hc v (B.coord i))

theorem form_expansion (B : Basis (Fin n) ℂ V) (Q : Hermitian V) (x y : V) :
    ∑ i, B.coord i x * Q.B (B i) y = Q.B x y := by
  change ∑ i, B.repr x i * Q.left y (B i) = Q.left y x
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (Q.left y) (B.sum_repr x)

theorem MatrixDerivative.form (B : Basis (Fin n) ℂ V) (h : MatrixDerivative ρ c X)
    (h₀ : c 0 = 1) (Q : Hermitian V) (v w : V) :
    HasDerivAt (fun t ↦ Q.B (ρ (c t) v) (ρ (c t) w))
      (Q.B (X v) w + Q.B v (X w)) 0 := by
  have hd : HasDerivAt (fun t ↦ ∑ i, B.coord i (ρ (c t) v) * Q.B (B i) (ρ (c t) w))
      (∑ i, (B.coord i (X v) * Q.B (B i) (ρ (c 0) w) +
        B.coord i (ρ (c 0) v) * Q.B (B i) (X w))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (h v (B.coord i)).fun_mul (h.form_right Q (B i) w)
  have h1 (z : V) : (1 : V ≃ₗ[ℂ] V) z = z := rfl
  simpa only [h₀, map_one, h1, Finset.sum_add_distrib, form_expansion] using hd

variable [TopologicalSpace G] {φ : G →* ℂ} {K : Subgroup G}

theorem Velocity.linear (B : Basis (Fin n) ℂ V) {q : Bool} (Y : LinearData q V)
    (hc : ∀ g, ρ g ∈ Y.group) (h : Velocity ρ φ K X) : X ∈ linearLie Y := by
  obtain ⟨c, _, _, _, _, hd⟩ := h
  exact (mem_linearLie Y X).mpr (hd.intertwine B _ fun t ↦ hc (c t))

theorem Velocity.unitary [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (Y : UnitaryData V)
    (hc : ∀ g, ρ g ∈ Y.group) (h : Velocity ρ φ K X) : X ∈ unitaryLie Y := by
  obtain ⟨c, _, h₀, _, _, hd⟩ := h
  rw [mem_unitaryLie]
  intro v w
  have he (t : ℝ) : Y.form.B (ρ (c t) v) (ρ (c t) w) = Y.form.B v w := hc (c t) v w
  have ht := hd.form B h₀ Y.form v w
  simp_rw [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

end BMSZ.Counting.Symmetric.Marked.Cartan
