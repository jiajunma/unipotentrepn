import CombUnipotent.Moment.Transport

/-! # Lemma 9.2 as correctness and completeness of the signed descent algorithm -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Mode

variable {e : Module.End ℂ V} {E : SYD}

theorem value_augment (z : Signs) (E : SYD) (i : ℕ) :
    value (augment z E.tail) i = E.value (i+1) + if i = 0 then z else 0 := by
  cases i with
  | zero => simp [add_comm]
  | succ i => simp

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem image_iff (hd : C.IsHoweDual D) (he : e ∈ C.p) (h : Reads C e E) :
    graded.Attained C D e ↔ (descend? E D.gradingSignature).isSome := by
  rw [graded_attained_iff C D hd he,descend_some,h.naive he]
  rfl

theorem descent_rows (hd : C.IsHoweDual D) (he : e ∈ C.p) (h : Reads C e E)
    {f : V →ₗ[ℂ] W} (hf : graded.Fibre C D e f) :
    Reads D (C.momentRight D f) (augment (D.gradingSignature - sig E.tail) E.tail) := by
  obtain ⟨hp,rfl,hn⟩ := hf
  refine ⟨(C.isNilpotent_momentLeft_iff D f).mp h.nilpotent,fun n ↦ ?_⟩
  rw [value_augment,← h.rows,h.naive he]
  have ha := C.descent_multiplicity D f hd hp hn n
  by_cases hz : n = 0
  · rw [ite_eq_left hz]
    exact Prod.ext (by simpa only [ite_eq_left hz] using! ha 1)
      (by simpa only [ite_eq_left hz] using! ha (-1))
  · rw [ite_eq_right hz,add_zero]
    exact Prod.ext (by simpa only [ite_eq_right hz,add_zero] using! ha 1)
      (by simpa only [ite_eq_right hz,add_zero] using! ha (-1))

/-- Every successful output labels the entire geometric descent. A failed test
excludes the original orbit from the moment image. -/
theorem lemma_9_2 (hd : C.IsHoweDual D) (he : e ∈ C.p) (h : Reads C e E) :
    (graded.Attained C D e ↔ sig E.tail ≤ D.gradingSignature) ∧
    (∀ F, descend? E D.gradingSignature = some F →
      ∃ u ∈ D.p, C.momentRight D '' graded.over C D e = graded.orbit D u ∧
        ∀ v ∈ graded.orbit D u, v ∈ D.p ∧ Reads D v F) := by
  have hi := (image_iff C D hd he h).trans (descend_some E _)
  refine ⟨hi,fun F hF ↦ ?_⟩
  have hl : sig E.tail ≤ D.gradingSignature :=
    (descend_some E _).mp (by rw [hF]; rfl)
  rw [descend?,ite_eq_left hl,Option.some.injEq] at hF
  subst F
  obtain ⟨f,hf⟩ := (graded.attained_iff C D hd e).mp (hi.mpr hl)
  have hu := C.momentRight_mem_p D hd f hf.1
  have hr := descent_rows C D hd he h hf
  refine ⟨_,hu,graded.descent C D hd hf,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨D.conj_mem_p ha hu,hr.conj hu ha⟩

end Signed

end BMSZ.Moment
