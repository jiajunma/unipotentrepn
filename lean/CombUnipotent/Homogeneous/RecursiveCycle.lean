import CombUnipotent.Homogeneous.PaintLift

/-! # Geometric construction of (4.22) with arbitrary intermediate classical models -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

/-- Construct the cycle using exclusively the starting line and the geometric
maps. There is no condition on the marked image in either constructor. -/
inductive Recursive : {ys : DualPart} → {q : Paint ys} →
    {T : Type} → [AddCommGroup T] → [Module ℂ T] → [FiniteDimensional ℂ T] →
    {Q : ClassicalSpace T} → MatchesPaint Q q → Expansion Q q → Prop where
  | start {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      {C : ClassicalSpace V} {q : Paint []} (hq : MatchesPaint C q) :
      Recursive hq (paintStart hq)
  | step {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
      {C : ClassicalSpace V} {P : ClassicalSpace W} {xs : DualPart} {x : ℕ}
      {t : Paint (x :: xs)} (hp : MatchesPaint P t) (hc : MatchesPaint C t.tail)
      {u : Expansion C t.tail} (previous : Recursive hc u) :
      Recursive hp (paintLift hp hc u)

theorem recursive_exists (h : MatchesPaint C p) : ∃ u, Recursive h u := by
  induction xs generalizing V with
  | nil => exact ⟨_,.start h⟩
  | cons x xs ih =>
    apply paint_space p.tail
    intro T _ _ _ Q hq
    obtain ⟨v,hv⟩ := ih hq
    exact ⟨_,.step h hq hv⟩

variable {h : MatchesPaint C p} {u v : Expansion C p}

theorem recursive_marks (hr : Recursive h u) : fixedMarks h.1 _ u = p.cycle := by
  induction hr with
  | start hq => exact paintStart_marks hq
  | step hp hc _ ih => exact paintLift_step hp hc ih

theorem recursive_nonneg (hr : Recursive h u) (z : Factors C p) : 0 ≤ u z := by
  induction hr with
  | start hq => exact paintStart_nonneg hq z
  | step hp hc _ ih => exact paintLift_nonneg hp hc ih z

theorem recursive_unique (hu : Recursive h u) (hv : Recursive h v) : u = v :=
  fixedMarks_injective h.1 ((recursive_marks hu).trans (recursive_marks hv).symm)

theorem recursive_iff : Recursive h u ↔ fixedMarks h.1 _ u = p.cycle := by
  refine ⟨recursive_marks,fun he ↦ ?_⟩
  obtain ⟨v,hv⟩ := recursive_exists h
  rwa [fixedMarks_injective h.1 (he.trans (recursive_marks hv).symm)]

end BMSZ.Homogeneous
