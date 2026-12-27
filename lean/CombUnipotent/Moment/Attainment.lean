import CombUnipotent.Moment.Quotients
import CombUnipotent.Moment.Lemma43

/-! # Existence in the left moment image for both domains -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {e : Module.End ℂ V}

theorem full_attained_iff (hd : C.IsHoweDual D) (he : e ∈ C.g) :
    full.Attained C D e ↔ finrank ℂ (range e) ≤ finrank ℂ W := by
  rw [attained_iff C D _ hd]
  constructor
  · rintro ⟨f,_,rfl,hn⟩
    have hk := (C.range_nondegenerate_iff D f).mp hn
    rw [← (C.descentEquiv D f hk).finrank_eq]
    exact Submodule.finrank_le _
  · intro h
    obtain ⟨i,hi,hB,_⟩ := (full_embedding C D hd he).mpr h
    let f := i ∘ₗ (ker e).mkQ
    have ht : C.momentLeft D f = e := by
      ext y
      apply C.form_ext_right
      intro x
      exact (C.bilAdjoint_spec D f x (f y)).trans (hB _ _)
    refine ⟨f,Submodule.mem_top,ht,(C.range_nondegenerate_iff D f).mpr ?_⟩
    rw [ht]
    ext x
    change i ((ker e).mkQ x) = 0 ↔ x ∈ ker e
    rw [map_eq_zero_iff i hi]
    exact Submodule.Quotient.mk_eq_zero _

/-- The nonnegativity of the two entries in (9.14) is sufficient for the
entire orbit, with no choice of an embedding left as a hypothesis. -/
theorem graded_attained_iff (hd : C.IsHoweDual D) (he : e ∈ C.p) :
    graded.Attained C D e ↔
      gradeRank C e 1 ≤ D.gradingSignature.1 ∧ gradeRank C e (-1) ≤ D.gradingSignature.2 := by
  rw [attained_iff C D _ hd,← graded_embedding C D hd he]
  exact C.exists_momentLeft_iff D he hd

end Mode

end BMSZ.Moment
