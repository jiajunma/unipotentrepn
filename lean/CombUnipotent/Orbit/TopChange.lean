import CombUnipotent.Orbit.Compatible
import CombUnipotent.Orbit.QuaternionicDeterminant

/-! # Top-wedge coordinates and the action of the isometry group -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {m : ℕ}

theorem gram_map (C : ClassicalSpace V) (b : Basis (Fin m) ℂ V) (f : Module.End ℂ V) :
    top (gram C (f ∘ b)) = top (gram C b) * (LinearMap.det f * LinearMap.det f) := by
  have h₁ : gram C (f ∘ b) = BilinForm.toMatrix b (C.B.comp f f) := by
    ext i j; rw [BilinForm.toMatrix_apply]; rfl
  have h₂ : gram C b = BilinForm.toMatrix b C.B := by
    ext i j; rw [BilinForm.toMatrix_apply]; rfl
  rw [reverse_factor,reverse_factor,h₁,h₂,BilinForm.toMatrix_comp b b,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose,det_toMatrix]
  ring

theorem gram_change (C : ClassicalSpace V) (b : Basis (Fin m) ℂ V) (v : Fin m → V) :
    top (gram C v) = top (gram C b) * (b.det v * b.det v) := by
  let f := b.constr ℂ v
  have he : f ∘ b = v := by ext i; exact b.constr_basis ℂ v i
  have hd : b.det v = LinearMap.det f := by rw [← he,b.det_comp,b.det_self,mul_one]
  rw [hd,← gram_map,he]

theorem wedge_change (b : Basis (Fin m) ℂ V) (v : Fin m → V) (F : V [⋀^Fin m]→ₗ[ℂ] ℂ) :
    F v = F b * b.det v := by
  conv_lhs => rw [F.eq_smul_basis_det b]
  rfl

theorem basis_of_unit (b : Basis (Fin m) ℂ V) {v : Fin m → V}
    (h : top (gram C v) = 1) : ∃ b' : Basis (Fin m) ℂ V, ⇑b' = v := by
  have hn : b.det v ≠ 0 := by
    intro he
    rw [gram_change C b,he,zero_mul,mul_zero] at h
    exact zero_ne_one h
  obtain ⟨hi,hs⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)
  exact ⟨Basis.mk hi hs.ge,Basis.coe_mk ..⟩

theorem unit_sign (b : Basis (Fin m) ℂ V) {v : Fin m → V}
    (hb : top (gram C b) = 1) (hv : top (gram C v) = 1) :
    b.det v = 1 ∨ b.det v = -1 := by
  rw [gram_change C b,hb,one_mul] at hv
  exact mul_self_eq_one_iff.mp hv

theorem wedge_iff (b : Basis (Fin m) ℂ V) (v : Fin m → V) :
    (∀ F : V [⋀^Fin m]→ₗ[ℂ] ℂ, F v = F b) ↔ b.det v = 1 := by
  exact ⟨fun h ↦ (h b.det).trans b.det_self,
    fun h F ↦ by rw [wedge_change b v F,h,mul_one]⟩

theorem basis_sign (b b' : Basis (Fin m) ℂ V) :
    LinearMap.det (b.equiv b' (Equiv.refl _)).toLinearMap = b.det b' := by
  have he : (b.equiv b' (Equiv.refl _)).toLinearMap ∘ b = ⇑b' := by ext; simp
  rw [← he,b.det_comp,b.det_self,mul_one]

end BMSZ.Orbit.Orientation
