import CombUnipotent.Moment.Lemma92

/-! # Extract a signed diagram from any nilpotent operator by finite rank computations -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable {e : Module.End ℂ V} {E F : SYD} {m : ℕ}

def extract (e : Module.End ℂ V) (m : ℕ) : SYD :=
  (List.range m).map (pair C e)

theorem ends_vanish {n : ℕ} (h : e^m = 0) (hm : m ≤ n) : ends C e n = 0 := by
  unfold ends kernelEnd
  rw [pow_eq_zero_of_le hm h,range_zero,inf_bot_eq,inf_bot_eq,finrank_bot]
  rfl

theorem Reads.unique {C : ClassicalSpace V} (r : Reads C e E) (s : Reads C e F) (i : ℕ) :
    E.value i = F.value i := (r.rows i).symm.trans (s.rows i)

variable [FiniteDimensional ℂ V]

theorem pair_vanish {n : ℕ} (h : e^m = 0) (hm : m ≤ n) : pair C e n = 0 := by
  have hs := ends_step C e n
  rw [ends_vanish C h hm,ends_vanish C h (Nat.le_succ_of_le hm),add_zero] at hs
  exact hs.symm

theorem extract_reads (h : e^m = 0) : Reads C e (extract C e m) := by
  refine ⟨⟨m,h⟩,fun i ↦ ?_⟩
  rcases lt_or_ge i m with hi | hi
  · simp [value,extract,List.getD,hi]
  · rw [pair_vanish C h hi]
    have hl : (extract C e m).length ≤ i := by simpa [extract] using hi
    rw [value,List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]
    rfl

theorem geometric_descent (hd : C.IsHoweDual D) (he : e ∈ C.p)
    (hm : e^m = 0) [FiniteDimensional ℂ W] :
    (Mode.graded.Attained C D e ↔
      (descend? (extract C e m) D.gradingSignature).isSome) ∧
    (∀ F, descend? (extract C e m) D.gradingSignature = some F →
      ∃ u ∈ D.p, C.momentRight D '' Mode.graded.over C D e = Mode.graded.orbit D u ∧
        ∀ v ∈ Mode.graded.orbit D u, v ∈ D.p ∧ Reads D v F) :=
  ⟨image_iff C D hd he (extract_reads C hm),(lemma_9_2 C D hd he (extract_reads C hm)).2⟩

end Signed

end BMSZ.Moment
