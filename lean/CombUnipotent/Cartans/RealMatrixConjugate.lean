import CombUnipotent.Cartans.RealMatrixDistinct

/-! # Composition of equivariant isometries between paired diagonal families -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open FormData
variable {I K U : Type} {D : FormData I} {E : FormData K} {F : FormData U}
  {S : Set (I → ℂ)} {T : Set (K → ℂ)} {R : Set (U → ℂ)}

theorem across.symm {f : Vec I ≃ₗ[ℂ] Vec K} (hf : across f S T) : across f.symm T S := by
  have hi {z : I → ℂ} {w : K → ℂ} (h : ∀ x, f (scales z x) = scales w (f x)) (y : Vec K) :
      f.symm (scales w y) = scales z (f.symm y) := by
    apply f.injective
    rw [f.apply_symm_apply,h,f.apply_symm_apply]
  constructor
  · intro w hw
    obtain ⟨z,hz,h⟩ := hf.2 w hw
    exact ⟨z,hz,hi h⟩
  · intro z hz
    obtain ⟨w,hw,h⟩ := hf.1 z hz
    exact ⟨w,hw,hi h⟩

theorem across.trans {f : Vec I ≃ₗ[ℂ] Vec K} {g : Vec K ≃ₗ[ℂ] Vec U}
    (hf : across f S T) (hg : across g T R) : across (f.trans g) S R := by
  constructor
  · intro z hz
    obtain ⟨w,hw,h⟩ := hf.1 z hz
    obtain ⟨v,hv,e⟩ := hg.1 w hw
    exact ⟨v,hv,fun x ↦ by rw [LinearEquiv.trans_apply,h,e]; rfl⟩
  · intro v hv
    obtain ⟨w,hw,e⟩ := hg.2 v hv
    obtain ⟨z,hz,h⟩ := hf.2 w hw
    exact ⟨z,hz,fun x ↦ by rw [LinearEquiv.trans_apply,h,e]; rfl⟩

variable [Fintype I] [Fintype K] [Fintype U]

theorem conjugate.symm (h : conjugate D E S T) : conjugate E D T S := by
  obtain ⟨f,hb,hj,hf⟩ := h
  refine ⟨f.symm,?_,?_,hf.symm⟩
  · intro x y
    rw [← hb,f.apply_symm_apply,f.apply_symm_apply]
  · intro x
    apply f.injective
    rw [f.apply_symm_apply,hj,f.apply_symm_apply]

theorem conjugate.trans (h : conjugate D E S T) (k : conjugate E F T R) :
    conjugate D F S R := by
  obtain ⟨f,hb,hj,hf⟩ := h
  obtain ⟨g,eb,ej,hg⟩ := k
  refine ⟨f.trans g,?_,?_,hf.trans hg⟩
  · intro x y
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,eb,hb]
  · intro x
    rw [LinearEquiv.trans_apply,hj,ej]
    rfl

end BMSZ.Counting.RealMatrix.Change
