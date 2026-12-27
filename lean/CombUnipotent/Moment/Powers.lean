import CombUnipotent.Moment.Attainment

/-! # Power ranks of the right moment on the regular locus -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W)

theorem range_power (hn : (D.B.restrict (range f)).Nondegenerate) (n : ℕ) :
    range (C.momentRight D f ^ (n+1)) = range (f ∘ₗ (C.momentLeft D f ^ (n+1))) := by
  have hk := (C.range_nondegenerate_iff D f).mp hn
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨x,hx⟩ := C.exists_range_projection D f hk w
    refine ⟨x,?_⟩
    rw [comp_apply,← C.momentRight_pow_apply,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
    exact congrArg (C.momentRight D f ^ n) (congrArg f hx)
  · rintro ⟨x,rfl⟩
    exact ⟨f x,C.momentRight_pow_apply D f _ x⟩

theorem kernel_power (hn : (D.B.restrict (range f)).Nondegenerate) (n : ℕ) :
    ker (f ∘ₗ (C.momentLeft D f ^ n)) = ker (C.momentLeft D f ^ (n+1)) := by
  rw [pow_succ',Module.End.mul_eq_comp,ker_comp,ker_comp,
    (C.range_nondegenerate_iff D f).mp hn]

theorem power_rank (hn : (D.B.restrict (range f)).Nondegenerate) (n : ℕ) :
    powerRank (C.momentRight D f) (n+1) = powerRank (C.momentLeft D f) (n+2) := by
  unfold powerRank
  rw [range_power C D f hn]
  have h := (f ∘ₗ (C.momentLeft D f ^ (n+1))).finrank_range_add_finrank_ker
  rw [kernel_power C D f hn] at h
  exact Nat.add_right_cancel (h.trans
    (C.momentLeft D f ^ (n+2)).finrank_range_add_finrank_ker.symm)

end Mode

end BMSZ.Moment
