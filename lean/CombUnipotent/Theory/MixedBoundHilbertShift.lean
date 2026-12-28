import CombUnipotent.Theory.MixedBoundHilbertOperators

/-! # Degree control of products and powers of linear symbols -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


def Raises (p : Poly B.V) (m : ℕ) : Prop :=
  ∀ j, ∀ z ∈ truncation B I j, operate B I p z ∈ truncation B I (j+m)

theorem X_raises (a : Coordinate B.V) : Raises B I (MvPolynomial.X a) 1 := by
  intro j
  induction j with
  | zero =>
    intro z hz
    rw [truncation,mem_bot] at hz
    rw [hz,map_zero]
    exact zero_mem _
  | succ j ih =>
    intro z hz
    rw [truncation] at hz ⊢
    obtain ⟨x,hx,y,⟨w,rfl⟩,rfl⟩ := mem_sup.mp hz
    rw [map_add]
    exact mem_sup.mpr ⟨_,ih x hx,_,raises B I j a w,rfl⟩

theorem operate_one (z : GradedQuotient B I) : operate B I 1 z = z := by
  obtain ⟨y,rfl⟩ := ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ_surjective z
  exact congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
    (one_smul (Poly B.V) y)

theorem Raises.mul {p q : Poly B.V} {a b : ℕ} (hp : Raises B I p a) (hq : Raises B I q b) :
    Raises B I (p*q) (a+b) := by
  intro j z hz
  have he : operate B I (p*q) z = operate B I q (operate B I p z) := by
    obtain ⟨y,rfl⟩ := ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ_surjective z
    rw [mul_comm]
    exact congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
      (mul_smul q p y)
  rw [he,← add_assoc]
  exact hq _ _ (hp _ _ hz)

theorem X_power (a : Coordinate B.V) : Raises B I (MvPolynomial.X a ^ n) n := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro j z hz
    rw [operate_one]
    exact hz
  | succ n ih =>
    rw [pow_succ]
    exact Raises.mul B I ih (X_raises B I a)

end BMSZ.Theory.MixedBound
