import CombUnipotent.Unitary.GradedOrbits

/-! # Solve both compact moment equations with arbitrary prescribed representatives -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

def Hit (C : Sides V) (D : Sides W) (T : Module.End ℂ V) (N : Module.End ℂ W) : Prop :=
  ∃ (A : W →ₗ[ℂ] V) (B : V →ₗ[ℂ] W), Edge C D A B ∧ A.comp B = T ∧ B.comp A = N

theorem rank_at_tail (h : Label C T F) (k : Label D N E) (hc : E.cols = cols F.tail) :
    finrank ℂ (range T) = finrank ℂ W := by
  have ht := h.shape 1
  rw [powerRank,pow_one] at ht
  rw [ht,← k.shape.size,hc,← tail_cols]
  cases F.cols <;> rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem hit_of_tail (h : Label C T F) (k : Label D N F.tail) : Hit C D T N := by
  let A := (range T).subtype
  let B := T.rangeRestrict
  have he : Edge C (sourceSides h.odd) A B := factor h.odd
  have hl : Label C (A.comp B) F := h
  have hd : finrank ℂ (range (A.comp B)) = finrank ℂ (range T) := rfl
  obtain ⟨f,hf,hg⟩ := (he.descend hl hd).related k
  refine ⟨A.comp f.symm.toLinearMap,f.toLinearMap.comp B,⟨?_,?_⟩,?_,?_⟩
  · intro b y
    obtain ⟨x,rfl⟩ := f.surjective y
    simp [hg,he.flip]
  · intro b x
    simp [hg,he.same]
  · ext x
    change A (f.symm (f (B x))) = T x
    rw [f.symm_apply_apply]
    rfl
  · ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    change f (B (A (f.symm (f x)))) = N (f x)
    rw [f.symm_apply_apply,hf]
    rfl

theorem hit_iff (h : Label C T F) (k : Label D N E) (hc : E.cols = cols F.tail) :
    Hit C D T N ↔ E = F.tail := by
  constructor
  · rintro ⟨A,B,he,rfl,rfl⟩
    exact k.unique (he.descend h (rank_at_tail h k hc)) hc rfl
  · rintro rfl
    exact hit_of_tail h k

theorem compact_iff (h : Label C T F) (k : Label D N E) (hc : E.cols = cols F.tail) :
    Hit C D.dual T N.dualMap ↔ E = oppose F.tail := by
  rw [hit_iff h k.dual ((oppose_cols E).trans hc)]
  exact ⟨fun he ↦ by simpa using congrArg oppose he,
    fun he ↦ by rw [he,oppose_twice]⟩

end BMSZ.TypeA.Induction.Graded
