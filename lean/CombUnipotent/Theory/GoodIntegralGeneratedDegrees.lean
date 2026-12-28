import CombUnipotent.Theory.GoodIntegralGeneratedRise

/-! # Degree, stability and commutators -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace X] {i : K →* D} {t : D →* (X →L[ℂ] X)}
  {P : Paths V D I} {A : Coordinate V → Module.End ℂ X}

/-- The two Lie algebra conditions needed in the generation argument. -/
structure Relations (i : K →* D) (t : D →* (X →L[ℂ] X))
    (A : Coordinate V → Module.End ℂ X) : Prop where
  invariant : ∀ S, Preserves i t S → FiniteDimensional ℂ S → Preserves i t (rise A S)
  bracket : ∀ S, Preserves i t S → FiniteDimensional ℂ S →
    ∀ a b x, x ∈ S → A a (A b x) - A b (A a x) ∈ rise A S

variable (A) (S : Submodule ℂ X)

def spaces : ℕ → Submodule ℂ X
  | 0 => ⊥
  | 1 => S
  | n+2 => rise A (spaces (n+1))

omit [TopologicalSpace X] in
theorem spaces_mono : Monotone (spaces A S) := by
  apply monotone_nat_of_le_succ
  rintro (_|n)
  · exact bot_le
  exact le_sup_left

omit [TopologicalSpace X] in
theorem spaces_step (a : Coordinate V) (n : ℕ) (x : X) (hx : x ∈ spaces A S n) :
    A a x ∈ spaces A S (n+1) := by
  cases n with
  | zero =>
    rw [spaces,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  | succ n => exact mem_rise a hx

variable (B : Moment.Differential P t) (r : Relations i t B.act)
    (h : Preserves i t S) (f : FiniteDimensional ℂ S)

include r h f in
theorem step_data (n : ℕ) : Preserves i t (spaces B.act S n) ∧
    FiniteDimensional ℂ (spaces B.act S n) := by
  induction n with
  | zero =>
    rw [spaces]
    refine ⟨fun k x hx ↦ ?_,inferInstance⟩
    rw [Submodule.mem_bot] at *
    rw [hx,map_zero]
  | succ n ih =>
    cases n with
    | zero => exact ⟨h,f⟩
    | succ n => exact ⟨r.invariant _ ih.1 ih.2,finite_rise B ih.2⟩

def filtration (r : Relations i t B.act) (h : Preserves i t S) (f : FiniteDimensional ℂ S) : Layers V X where
  space := spaces B.act S
  start := rfl
  mono := spaces_mono _ _
  act := B.act
  step := spaces_step _ _
  bracket a b n x hx := by
    cases n with
    | zero =>
      rw [spaces,Submodule.mem_bot] at hx
      simp only [hx,map_zero,sub_zero]
      exact Submodule.zero_mem _
    | succ n =>
      have z := step_data S B r h f (n+1)
      exact r.bracket _ z.1 z.2 a b x hx

end BMSZ.Theory.GoodIntegral.Generation
