import CombUnipotent.Moment.Embedding

/-! # The two quotient forms and their numerical embedding tests -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {e : Module.End ℂ V}

/-- No grading constraint on the full moment map. -/
def fullQuotient (hd : C.IsHoweDual D) (he : e ∈ C.g) :
    Space D.ε 1 (V ⧸ ker e) where
  B := C.quotientForm he
  S := 1
  nd := C.quotientForm_nondegenerate he
  swap x y := by rw [hd.ε_eq,C.quotientForm_swap he x y]
  inv _ := rfl
  mult _ _ := (one_mul _).symm

/-- On the polarized Hom space the induced grading is the negative of the
source grading. Under the quotient-to-image isomorphism it becomes S. -/
def gradedQuotient (hd : C.IsHoweDual D) (he : e ∈ C.p) :
    Space D.ε D.d (V ⧸ ker e) where
  B := C.descentForm he
  S := C.descentGrading he
  nd := C.descentForm_nondegenerate he
  swap x y := by rw [hd.ε_eq,C.descentForm_swap he x y]
  inv := C.descentGrading_sq he
  mult x y := by rw [hd.d_eq,C.descentForm_grading he x y]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem trivial_grades {ε : ℂ} (A : Space ε 1 V) (h : A.S = 1) :
    A.dim 1 = finrank ℂ V ∧ A.dim (-1) = 0 := by
  have he : A.dim 1 = finrank ℂ V := by
    have ht : eigenspace A.S 1 = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [mem_eigenspace_iff,h,one_smul]
      rfl
    rw [Space.dim,ht,finrank_top]
  exact ⟨he,by have := A.dim_total; omega⟩

theorem full_embedding (hd : C.IsHoweDual D) (he : e ∈ C.g) :
    (fullQuotient C D hd he).Embeds (Space.plain D) ↔ finrank ℂ (range e) ≤ finrank ℂ W := by
  obtain ⟨h,k⟩ := trivial_grades (fullQuotient C D hd he) rfl
  obtain ⟨a,b⟩ := trivial_grades (Space.plain D) rfl
  rw [Space.embeds_iff _ _ D.ε_sq (one_mul _),h,k,a,b,e.quotKerEquivRange.finrank_eq]
  exact and_iff_left le_rfl

def gradeRank (e : Module.End ℂ V) (a : ℂ) :=
  finrank ℂ ↥(eigenspace C.S a ⊓ range e)

theorem graded_embedding (hd : C.IsHoweDual D) (he : e ∈ C.p) :
    (gradedQuotient C D hd he).Embeds (Space.graded D) ↔
      gradeRank C e 1 ≤ D.gradingSignature.1 ∧ gradeRank C e (-1) ≤ D.gradingSignature.2 := by
  have heq (a : ℂ) : (gradedQuotient C D hd he).dim a = gradeRank C e a :=
    (C.quotientGradeEquiv he a).finrank_eq
  rw [Space.embeds_iff _ _ D.ε_sq D.d_sq,heq,heq]
  rfl

end Mode

end BMSZ.Moment
