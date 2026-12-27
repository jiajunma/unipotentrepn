import CombUnipotent.Cayley.HomPeak

/-! # Identify each graded Hom space with the corresponding kernel quotient -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}
open Moment.Strings
variable [FiniteDimensional ℂ V] {s : Analysis.Kind} (hs : RowType C s 0)
variable {a : ℂ}

/-- The grading of the multiplicity space corresponding to grade a in the kernel. -/
def grade (t : Normal C) (hs : RowType C s 0) (n : ℕ) (a : ℂ) :=
  orientation (row t hs n).d n * a

theorem grade_spec (t : Normal C) (n : ℕ) (a : ℂ) :
    orientation (row t hs n).d n * grade t hs n a = a := by
  unfold grade orientation
  split <;> simp

theorem grade_same (hd : (row t hs n).d = 1) (a : ℂ) : grade t hs n a = a := by
  norm_num [grade,orientation,hd]

abbrev Graded (t : Normal C) (hs : RowType C s 0) (n : ℕ) (a : ℂ) :=
  eigenspace (row t hs n).S (grade t hs n a)

theorem graded_dim (ha : a*a = 1) :
    finrank ℂ (Graded t hs n a) = finrank ℂ (C.kernelEndPiece t.X n a) := by
  obtain ⟨b,hb,he⟩ := grade_choice (row t hs n) n ha
  have hor : orientation (row t hs n).d n ≠ 0 := by unfold orientation; split <;> simp
  have hh := mul_left_cancel₀ hor (hb.trans (grade_spec hs t n a).symm)
  rw [Graded,← hh,← he]
  rcases mul_self_eq_one_iff.mp ha with h|h
  · rw [h]
    exact congrArg Prod.fst (signed_row t hs n)
  · rw [h]
    exact congrArg Prod.snd (signed_row t hs n)

theorem end_mem (f : Graded t hs n a) : endpoint t n f.val ∈ C.kernelEnd t.X n a := by
  have h := endpoint_peak hs t n
  refine ⟨⟨(h.level f.val).1,mem_eigenspace_iff.mpr ?_⟩,(h.level f.val).2⟩
  rw [h.grade,mem_eigenspace_iff.mp f.prop,smul_smul,grade_spec,map_smul]

def toEnd (t : Normal C) (hs : RowType C s 0) (n : ℕ) (a : ℂ) :
    Graded t hs n a →ₗ[ℂ] C.kernelEndPiece t.X n a :=
  let Q := (C.kernelEnd t.X (n+1) a).comap (C.kernelEnd t.X n a).subtype
  Q.mkQ ∘ₗ ((endpoint t n).domRestrict (Graded t hs n a)).codRestrict _ (end_mem hs)

theorem toEnd_injective : Function.Injective (toEnd t hs n a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hz := (Submodule.Quotient.mk_eq_zero _).mp hf
  change endpoint t n f.val ∈ C.kernelEnd t.X (n+1) a at hz
  exact Subtype.ext ((endpoint_peak hs t n).independent f.val ⟨hz.1.1,hz.2⟩)

def toEndEquiv (t : Normal C) (hs : RowType C s 0) (n : ℕ) (ha : a*a = 1) :
    Graded t hs n a ≃ₗ[ℂ] C.kernelEndPiece t.X n a :=
  LinearEquiv.ofInjectiveOfFinrankEq (K := ℂ) (V := ↥(Graded t hs n a))
    (V' := C.kernelEndPiece t.X n a) (toEnd t hs n a)
    (toEnd_injective (t := t) (n := n) (a := a) hs)
    (graded_dim (t := t) (n := n) (a := a) hs ha)

end St

end BMSZ.Cayley
