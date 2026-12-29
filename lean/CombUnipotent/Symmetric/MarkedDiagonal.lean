import CombUnipotent.Symmetric.MarkedTorus
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Diagonal automorphisms in an arbitrary basis of the standard space -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module Finset

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Basis (Fin n) ℂ V)

def scale (z : Fin n → ℂˣ) : V ≃ₗ[ℂ] V :=
  B.equiv (B.unitsSMul z) (Equiv.refl _)

theorem scale_apply (z : Fin n → ℂˣ) (i : Fin n) :
    scale B z (B i) = (z i : ℂ) • B i := by
  rw [scale, Basis.equiv_apply, Equiv.refl_apply, Basis.unitsSMul_apply]
  rfl

def diag : (Fin n → ℂˣ) →* V ≃ₗ[ℂ] V where
  toFun := scale B
  map_one' := B.ext' fun i ↦ by simp [scale_apply]
  map_mul' z y := B.ext' fun i ↦ by
    change scale B (z * y) (B i) = scale B z (scale B y (B i))
    rw [scale_apply, scale_apply, map_smul, scale_apply, smul_smul, Pi.mul_apply, Units.val_mul,
      mul_comm]

theorem diag_apply (z : Fin n → ℂˣ) (i : Fin n) :
    diag B z (B i) = (z i : ℂ) • B i := scale_apply B z i

theorem diag_injective : Function.Injective (diag B) := by
  intro z y h
  funext i
  apply Units.ext
  apply smul_left_injective ℂ (B.ne_zero i)
  exact (diag_apply B z i).symm.trans ((DFunLike.congr_fun h (B i)).trans (diag_apply B y i))

theorem diag_matrix (z : Fin n → ℂˣ) :
    LinearMap.toMatrix B B (diag B z).toLinearMap =
      Matrix.diagonal (fun i ↦ (z i : ℂ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change B.repr (diag B z (B j)) i = _
  rw [diag_apply, map_smul, B.repr_self]
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.diagonal, h]

theorem diag_det (z : Fin n → ℂˣ) :
    (LinearEquiv.det (diag B z) : ℂ) = ∏ i, (z i : ℂ) := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix B, diag_matrix, Matrix.det_diagonal]

/-- The inverse image of the group preserving each individual line. -/
def lineGroup {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℂ] V) : Subgroup G :=
  (diag B).range.comap ρ

variable {G : Type*} [Group G] (ρ : G →* V ≃ₗ[ℂ] V)

theorem mem_lineGroup (g : G) :
    g ∈ lineGroup B ρ ↔ ∀ i, ρ g (B i) ∈ ℂ ∙ B i := by
  constructor
  · rintro ⟨z, hz⟩ i
    change diag B z = ρ g at hz
    rw [← hz, diag_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro h
    have he (i : Fin n) : ∃ z : ℂˣ, (z : ℂ) • B i = ρ g (B i) := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h i)
      have hne : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact B.ne_zero i ((ρ g).injective (hc.symm.trans (map_zero _).symm))
      exact ⟨Units.mk0 c hne, hc⟩
    choose z hz using he
    exact ⟨z, B.ext' fun i ↦ (diag_apply B z i).trans (hz i)⟩

end BMSZ.Counting.Symmetric.Marked.Frame
