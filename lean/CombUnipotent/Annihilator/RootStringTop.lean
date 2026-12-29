import CombUnipotent.Annihilator.RootStringWeight

/-! # Primitive vectors above a given nonzero weight vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem commute_powers (E F : End ℂ V) (x : V) (he : E x = 0) (hc : ∀ n : ℕ, (E * F - F * E) ((F^n) x) = 0) (k : ℕ) :
  E ((F^k) x) = 0 := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := hc k
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, sub_eq_zero] at h
    rw [h, ih, map_zero]

/-- A locally nilpotent raising operator reaches a nonzero primitive
vector. Track its Cartan eigenvalue without a finite-dimensionality assumption. -/
theorem primitive_above (H E : End ℂ V) (lam : ℂ)
    (hc : ∀ y : V, H (E y) = E (H y) + (2 : ℂ) • E y)
    (x : V) (hx : x ≠ 0) (hw : H x = lam • x) (hn : x ∈ E.maxGenEigenspace 0) :
    ∃ k : ℕ, (E^k) x ≠ 0 ∧ E ((E^k) x) = 0 ∧
      H ((E^k) x) = (lam + (k : ℂ) * 2) • ((E^k) x) := by
  rw [Module.End.mem_maxGenEigenspace] at hn
  simp only [zero_smul, sub_zero] at hn
  obtain ⟨r, hr⟩ := hn
  induction r with
  | zero => exact (hx (by simpa using hr)).elim
  | succ r ih =>
    by_cases h : (E^r) x = 0
    · exact ih h
    · rw [pow_succ', Module.End.mul_apply] at hr
      exact ⟨r, h, hr, string_weight H E lam 2 hc x hw r⟩

end BMSZ.Counting.Continuation.AV.StringOperator
