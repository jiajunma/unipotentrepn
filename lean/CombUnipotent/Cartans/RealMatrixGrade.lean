import CombUnipotent.Cartans.RealMatrixClassical

/-! # Trace of the grading on an orthogonal Cartan model -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module LinearMap

theorem grading_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) :
    trace ℂ V C.S = (C.gradingSignature.1 : ℂ) - C.gradingSignature.2 := by
  let P := Module.End.eigenspace C.S 1
  let Q := Module.End.eigenspace C.S (-1)
  let E := Submodule.prodEquivOfIsCompl P Q C.grading_isCompl
  let f : Module.End ℂ P := LinearMap.id
  let g : Module.End ℂ Q := -LinearMap.id
  have he : C.S = E.conj (prodMap f g) := by
    ext v
    obtain ⟨⟨p,q⟩,rfl⟩ := E.surjective v
    simp only [LinearEquiv.conj_apply,comp_apply,LinearEquiv.coe_toLinearMap,
      E.symm_apply_apply]
    change C.S (p.val + q.val) = p.val + -q.val
    rw [map_add,Module.End.mem_eigenspace_iff.mp p.property,
      Module.End.mem_eigenspace_iff.mp q.property,one_smul,neg_smul,one_smul]
  rw [he,trace_conj',trace_prodMap']
  change trace ℂ P LinearMap.id + trace ℂ Q (-LinearMap.id) =
    (finrank ℂ P : ℂ) - finrank ℂ Q
  rw [map_neg,trace_id,trace_id,sub_eq_add_neg]

namespace FormData
variable {I : Type} [Fintype I] [DecidableEq I] (D : FormData I)

theorem signature_difference :
    (D.space.gradingSignature.1 : ℂ) - D.space.gradingSignature.2 =
    ∑ i, if D.grade i = i then D.sign i else 0 := by
  rw [← grading_trace,D.space_S,trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)]
  unfold Matrix.trace
  apply sum_congr rfl
  intro i _
  simp [Matrix.diag_apply,L_apply,Pi.single_apply]

theorem signature_eq (p q : ℕ)
    (hs : Fintype.card I = p+q)
    (hd : (∑ i, if D.grade i = i then D.sign i else 0) = (p : ℂ)-q) :
    D.space.gradingSignature = (p,q) := by
  have ht := D.space.gradingSignature_sum
  rw [show finrank ℂ (Vec I) = Fintype.card I from Module.finrank_pi _,hs] at ht
  have hr : D.space.gradingSignature.1 + q = p + D.space.gradingSignature.2 := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_add,Nat.cast_add]
    exact sub_eq_sub_iff_add_eq_add.mp (D.signature_difference.trans hd)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

end FormData

end BMSZ.Counting.RealMatrix
