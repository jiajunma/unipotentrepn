import CombUnipotent.Moment.Family
import CombUnipotent.Moment.Lemma44

/-! # Realizing every admissible signed list on the given symmetric pair -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open BMSZ.Orbit.OrthogonalFamily

variable {C : ClassicalSpace V} {l : ℕ} (A : StringFamily C l)

theorem peaks (i : Fin l) :
    Peak (combined A).space (A.M i).space A.X i.val (topMap A i) := by
  refine ⟨end_of_string A i,independent A i,fun x ↦ ?_⟩
  funext j
  rw [component,topMap,comp_apply,comp_apply,LinearMap.single_apply,LinearMap.single_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,on_first]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

/-- The real and graded string models give the very same list. -/
theorem same_rows : Signed.Reads (combined A).space A.X (A.element.read l) := by
  rw [A.read]
  exact (compare (A := fun i ↦ (A.M i).space) (odd A) (topMap A) (peaks A)
    (LinearEquiv.refl ℂ A.module)).2

theorem signature : (combined A).space.gradingSignature = A.family.space.gradingSignature :=
  ((same_rows A).signature (odd A)).symm.trans (A.element.read_signature A.nilpotent)

theorem minus_transport {D : ClassicalSpace W} {T : Module.End ℂ V} (ht : T ∈ C.p)
    {f : V ≃ₗ[ℂ] W} (hf : ∀ x y, D.B (f x) (f y) = C.B x y)
    (hs : ∀ x, D.S (f x) = f (C.S x)) : f.conj T ∈ D.p := by
  refine ⟨skew_transport ht.1 hf,fun x ↦ ?_⟩
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [hs,LinearEquiv.conj_apply_apply,LinearEquiv.conj_apply_apply,
    f.symm_apply_apply,f.symm_apply_apply,hs,ht.2,map_neg]

theorem realize [FiniteDimensional ℂ V] {s : Analysis.Kind} {E : SYD}
    (hs : RowType C s 0) (h : Typed s E) (hz : sig E = C.gradingSignature) :
    ∃ T ∈ C.p, Signed.Reads C T E := by
  obtain ⟨A,he⟩ := h.family hs
  have hr := same_rows A
  rw [he] at hr
  have hh := (hr.signature (odd A)).symm.trans hz
  obtain ⟨f,hf⟩ := ((Space.graded (combined A).space).classification (Space.graded C)).mpr
    ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have ht := minus_transport (D := C) (f := f) (odd A) hf.form hf.grade
  refine ⟨_,ht,hr.transport (f := f) (odd A) ht ?_ hf.grade⟩
  intro x
  rw [LinearEquiv.conj_apply_apply,f.symm_apply_apply]

end Strings

end BMSZ.Moment
