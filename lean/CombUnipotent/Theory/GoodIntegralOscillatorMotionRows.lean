import CombUnipotent.Theory.GoodIntegralOscillatorMotionTensor

/-! # Complex row stability from compact unitary tangents -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Motion

variable {ι : Type} [Fintype ι]

open Skew
open Complex (I)

def CompactPaths (U : Submodule ℂ (Entries ι)) : Prop :=
  ∀ H, opposite H = -H → ∃ A, start A ∧ tangent A H ∧
    ∀ t p, p ∈ U → apply (tensor (A t)) p ∈ U

variable {U : Submodule ℂ (Entries ι)} (h : CompactPaths U)

include h

theorem differentiate {H : ι → ι → ℂ} (he : opposite H = -H)
    {p : Entries ι} (hp : p ∈ U) : field (delta H) p ∈ U := by
  obtain ⟨A,h₀,hd,hp'⟩ := h H he
  exact stable (begin_tensor h₀) (tangent_tensor h₀ hd) (fun t ↦ hp' t p hp)

theorem extend (H : ι → ι → ℂ) {p : Entries ι} (hp : p ∈ U) :
    field (delta H) p ∈ U := by
  have h₁ := differentiate h (H := H + (-1:ℂ) • opposite H) (by
    funext i j
    simp [opposite]) hp
  have h₂ := differentiate h (H := I • (H + opposite H)) (by
    funext i j
    simp [opposite,add_comm]
    ring) hp
  rw [delta_add,delta_smul,field_plus,field_smul,neg_one_smul] at h₁
  rw [delta_smul,delta_add,field_smul,field_plus] at h₂
  have h₃ := U.smul_mem I⁻¹ h₂
  rw [inv_smul_smul₀ Complex.I_ne_zero] at h₃
  have he := U.add_mem h₁ h₃
  rw [add_add_add_comm,neg_add_cancel,add_zero,← two_smul ℂ] at he
  simpa only [inv_smul_smul₀ (two_ne_zero : (2:ℂ) ≠ 0)] using U.smul_mem (2:ℂ)⁻¹ he

theorem rows : Proj.Stable U := by
  intro r t p hp
  rw [← delta_basic]
  exact extend h _ hp

end Motion
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
