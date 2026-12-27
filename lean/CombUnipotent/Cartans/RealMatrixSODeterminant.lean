import CombUnipotent.Cartans.RealMatrixTransporter
import CombUnipotent.Cartans.RealMatrixDetReflection

/-! # The index-two criterion for splitting of real orthogonal conjugacy classes -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

theorem Special.orth (h : Special C H K) : Orth C H K := by
  obtain ⟨g,hg,_⟩ := h
  exact ⟨g,hg⟩

theorem Special.refl (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) : Special C H H :=
  ⟨_,Sends.refl C H,LinearMap.det_id⟩

theorem Special.symm (h : Special C H K) : Special C K H := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨_,hg.symm,by simpa only [hd,mul_one] using symm_det g⟩

theorem Special.trans (h : Special C H K) (k : Special C K N) : Special C H N := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hd⟩ := k
  exact ⟨_,hf.trans hg,by rw [trans_det,he,hd,one_mul]⟩

variable [FiniteDimensional ℂ V]

theorem Sends.det_cases (h : Sends C f H K) :
    LinearMap.det f.toLinearMap = 1 ∨ LinearMap.det f.toLinearMap = -1 :=
  mul_self_eq_one_iff.mp (Analysis.Symplectic.Two.Fock.full_square (C := C) ⟨f,h.real⟩)

theorem Sends.symm_det_eq (h : Sends C f H K) :
    LinearMap.det f.symm.toLinearMap = LinearMap.det f.toLinearMap := by
  have hd := symm_det f
  rcases h.det_cases with hp|hp <;> simp [hp] at hd ⊢
  · exact hd
  · exact neg_eq_iff_eq_neg.mp hd

theorem Sends.special (h : Sends C f H K) :
    Special C H K ↔ LinearMap.det f.toLinearMap = 1 ∨ Reversing C H := by
  constructor
  · rintro ⟨g,hg,hd⟩
    rcases h.det_cases with he|he
    · exact .inl he
    exact .inr ⟨_,hg.trans h.symm,by rw [trans_det,h.symm_det_eq,hd,he,mul_one]⟩
  · rintro (he|⟨g,hg,hd⟩)
    · exact ⟨_,h,he⟩
    rcases h.det_cases with he|he
    · exact ⟨_,h,he⟩
    exact ⟨_,hg.trans h,by rw [trans_det,hd,he,neg_mul_neg,one_mul]⟩

theorem Orth.special (h : Orth C H K) (hr : Reversing C H) : Special C H K := by
  obtain ⟨_,hf⟩ := h
  exact hf.special.mpr (.inr hr)

theorem Sends.two (h : Sends C f H K) (hd : LinearMap.det f.toLinearMap = -1)
    (hn : Orth C H N) : Special C H N ∨ Special C K N := by
  obtain ⟨g,hg⟩ := hn
  rcases hg.det_cases with he|he
  · exact .inl ⟨_,hg,he⟩
  exact .inr ⟨_,h.symm.trans hg,by rw [trans_det,h.symm_det_eq,hd,he,neg_mul_neg,one_mul]⟩

end BMSZ.Counting.RealMatrix.Regular
