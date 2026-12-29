import CombUnipotent.Symmetric.MarkedEigenlineRays

/-! # Group and Lie eigenvectors for the whole diagonal subgroup -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] (B : Basis (Fin n) ℂ V) (a : S n)
  (ρ : Representation ℂ (V ≃ₗ[ℂ] V) U) (d : End ℂ V →ₗ[ℂ] End ℂ U)

/-- Coordinate derivatives of all coefficients. No eigenvector is specified. -/
def CoordinateAction : Prop :=
  ∀ i v (L : Dual ℂ U), HasDerivAt (fun t : ℂ ↦ L (ρ (diag B (coordRay i t)) v))
    (L (d (basisAxis B i).val v)) 0

theorem diagonal_action_ext (v : U) (μ : Dual ℂ (diagonalLie B))
    (he : ∀ i, d (basisAxis B i).val v = μ (basisAxis B i) • v)
    (H : diagonalLie B) : d H.val v = μ H • v := by
  let f : diagonalLie B →ₗ[ℂ] U :=
    { toFun := fun Z ↦ d Z.val v
      map_add' := by
        intro X Y
        change d (X.val + Y.val) v = _
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c X
        change d (c • X.val) v = c • d X.val v
        rw [map_smul, LinearMap.smul_apply] }
  change f H = μ H • v
  rw [← diagonal_expansion B H, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, show f (basisAxis B i) = _ from he i, smul_smul, smul_eq_mul]

variable (hd : CoordinateAction B ρ d)

include hd in
theorem diagonal_eigen_iff (β : Fin n → ℤ) (v : U) :
    (∀ z, ρ (diag B z) v = monomial (arrange a β) z • v) ↔
      ∀ H : diagonalLie B, d H.val v = integralWeight B a β H • v := by
  constructor
  · intro h
    apply diagonal_action_ext B d
    intro i
    have ht := ray_eigen_forward (ρ.comp (diag B)) i _ (hd i) v (arrange a β)
      (fun t ↦ h (coordRay i t))
    exact ht.trans (congrArg (fun z : ℂ ↦ z • v) (integralWeight_axis_value B a β i).symm)
  · intro h
    apply torus_of_coordinate_eigen (ρ.comp (diag B)) v (arrange a β)
    intro i
    apply ray_eigen_reverse (ρ.comp (diag B)) i _ (hd i)
    rw [h, integralWeight_axis_value]

include hd in
theorem eigencharacter_integral (v : U) (hv : v ≠ 0) (χ : (Fin n → ℂˣ) →* ℂ)
    (he : ∀ z, ρ (diag B z) v = χ z • v) :
    ∃! β : Fin n → ℤ, χ = monomial (arrange a β) := by
  obtain ⟨L, hL⟩ := dual_value_one v hv
  exact ordered_monomial_unique a χ
    (regular_of_eigenvector (ρ.comp (diag B)) χ v he L hL
      (fun i ↦ (hd i v L).differentiableAt))

theorem integralModel_eigenbasis (M : IntegralModel B)
    (D : End ℂ V →ₗ[ℂ] End ℂ M.space) (h : CoordinateAction B M.act D)
    (i : M.label) (H : diagonalLie B) :
    D H.val (M.basis i) =
      integralWeight B a ((arrange a).symm (M.weights i)) H • M.basis i :=
  (diagonal_eigen_iff B a M.act D h _ _).mp (model_reorder_eigen B a M i) H

end BMSZ.Counting.Symmetric.Marked.Cartan
