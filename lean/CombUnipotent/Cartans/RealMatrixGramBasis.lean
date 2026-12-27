import CombUnipotent.Cartans.RealMatrixGram

/-! # Orthonormal real families of the required size on each graded piece -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

namespace RealBasis

theorem family (he : C.ε*C.d = 1)
    {U : Submodule ℂ V} (hu : ∀ x ∈ U, C.J x ∈ U)
    (n : ℕ) (hn : n ≤ finrank ℂ U) :
    ∃ f : Fin n → V, (∀ i, f i ∈ U) ∧ (∀ i, C.J (f i) = f i) ∧
      ∀ i j, C.h (f i) (f j) = if i = j then 1 else 0 := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,hf,hj,hg⟩ := ih (by omega)
    obtain ⟨x,hx,hjp,hxx,hxf⟩ := real_perpendicular he hu hj
      (by rw [Fintype.card_fin]; omega)
    refine ⟨Fin.cons x f, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ j => exact hf j
    · intro i
      cases i using Fin.cases with
      | zero => exact hjp
      | succ j => exact hj j
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hxx,hxf,hg,Ne.symm (Fin.succ_ne_zero _)]
      rw [← C.h_conj,hxf,map_zero]

theorem eigenspace (he : C.ε = 1) (hd : C.d = 1) (μ : ℂ)
    (hc : conj μ = μ) (n : ℕ) (hn : n = finrank ℂ (C.S.eigenspace μ)) :
    ∃ f : Fin n → V, (∀ i, f i ∈ C.S.eigenspace μ) ∧ (∀ i, C.J (f i) = f i) ∧
      ∀ i j, C.h (f i) (f j) = if i = j then 1 else 0 := by
  refine family (by rw [he,hd,one_mul]) ?_ _ hn.le
  intro x hx
  rw [mem_eigenspace_iff] at hx ⊢
  have h := C.J_S x
  rwa [hx,map_smulₛₗ,hc,hd,one_smul,eq_comm] at h
end RealBasis

end BMSZ.Counting.RealMatrix.Regular
