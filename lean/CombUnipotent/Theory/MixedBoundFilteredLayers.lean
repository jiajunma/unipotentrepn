import CombUnipotent.Theory.MixedBoundFilteredSpan

/-! # The symbol module of a filtered algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]
variable (B : Filtered R)


def level : ℕ → Submodule ℂ R
  | 0 => ⊥
  | n+1 => B.V ^ n

theorem monotone_level : Monotone (level B) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact bot_le
  exact pow_le_pow_right₀ B.unit (Nat.le_succ n)

theorem raise (r : R) (hr : r ∈ B.V) (n : ℕ) (x : R)
    (h : x ∈ level B n) : r*x ∈ level B (n+1) := by
  cases n with
  | zero =>
    rw [level,Submodule.mem_bot] at h
    rw [h,mul_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [level,pow_succ']
    exact Submodule.mul_mem_mul hr h

def filtration : Layers B.V R where
  space := level B
  start := rfl
  mono := monotone_level B
  act a := LinearMap.mulLeft ℂ ((coordinates B).choose a).val
  step a := raise B _ ((coordinates B).choose a).prop
  bracket a b n x h := by
    have ht := B.commutator _ ((coordinates B).choose a).prop _ ((coordinates B).choose b).prop
    have hy := raise B _ ht n x h
    rw [sub_mul,mul_assoc,mul_assoc] at hy
    exact hy

theorem occurs (r : R) (h : r ∈ B.V) :
    ∃ a, (filtration B).act a = LinearMap.mulLeft ℂ r := by
  obtain ⟨a,ha⟩ := (coordinates B).choose_spec ⟨r,h⟩
  exact ⟨a,congrArg (fun z : B.V ↦ LinearMap.mulLeft ℂ z.val) ha⟩

end BMSZ.Theory.MixedBound
