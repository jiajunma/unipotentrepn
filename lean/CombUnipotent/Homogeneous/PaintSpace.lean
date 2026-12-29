import CombUnipotent.Homogeneous.FixedCharacters

/-! # Classical spaces of an extended painting and of its tail -/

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

def MatchesPaint (C : ClassicalSpace V) (p : Paint xs) : Prop :=
  Realizes C p.kind ∧ C.gradingSignature = p.sign

/-- Every parameter can be evaluated on a classical space of the prescribed type. -/
theorem paint_space (p : Paint xs) {R : Prop}
    (use : ∀ {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T],
      ∀ Q : ClassicalSpace T, MatchesPaint Q p → R) : R := by
  apply supplement (Analysis.SectionTen.valid_iff.mp (paint_valid p)).1
  intro T _ _ _ Q hr hs
  exact use Q ⟨hr,hs⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem dual_spaces (hp : Realizes P b) (hc : Realizes C b.dual) : P.IsHoweDual C := by
  constructor
  · rw [hc.2,hp.2]
    cases b <;> simp [Analysis.Kind.dual,BMSZ.Orbit.orthogonal]
  rw [hc.1,hp.1,ordinaryGrade_dual]

variable (hp : MatchesPaint P t) (hc : MatchesPaint C t.tail)

include hc in
omit [FiniteDimensional ℂ V] in
theorem tail_realizes : Realizes C t.kind.dual := t.dual ▸ hc.1

include hp hc in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem paint_dual_spaces : P.IsHoweDual C := dual_spaces hp.1 (tail_realizes hc)

include hc

omit [FiniteDimensional ℂ V] in
theorem tail_valid : Analysis.RootDensity.Valid t.kind.dual
    C.gradingSignature.1 C.gradingSignature.2 := by
  rw [← t.dual]
  exact painting_valid hc.2

theorem tail_good : Orbit.Good t.kind (paintShape t) (finrank ℂ V) := by
  rw [← C.gradingSignature_sum,hc.2]
  exact paint_good t

theorem tail_descent :
    paintShape t.tail = DualPart.momentDescent (paintShape t) (finrank ℂ V) := by
  rw [← C.gradingSignature_sum,hc.2]
  exact (paint_descent t).symm

end BMSZ.Homogeneous
