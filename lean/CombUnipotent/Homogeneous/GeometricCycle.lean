import CombUnipotent.Homogeneous.RecursiveCycle

/-! # The associated cycle of an extended painting on a fixed classical space -/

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

variable (h : MatchesPaint C p)

/-- The intrinsic expansion of AC in the free group on admissible geometric data. -/
def geometricTerms : Expansion C p := (recursive_exists h).choose

theorem geometricTerms_spec : Recursive h (geometricTerms h) :=
  (recursive_exists h).choose_spec

theorem geometricTerms_marks : fixedMarks h.1 _ (geometricTerms h) = p.cycle :=
  recursive_marks (geometricTerms_spec h)

theorem geometricTerms_nonneg (z : Factors C p) : 0 ≤ geometricTerms h z :=
  recursive_nonneg (geometricTerms_spec h) z

theorem geometricTerms_start {q : Paint []} (hq : MatchesPaint C q) :
    geometricTerms hq = paintStart hq :=
  recursive_unique (geometricTerms_spec hq) (.start hq)

theorem geometricTerms_step (hp : MatchesPaint P t) (hc : MatchesPaint C t.tail) :
    geometricTerms hp = paintLift hp hc (geometricTerms hc) :=
  recursive_unique (geometricTerms_spec hp) (.step hp hc (geometricTerms_spec hc))

/-- AC of (4.22) in the complexified Grothendieck group of equivariant bundles. -/
def geometricCycle : Classes (orbitBundles (dataCover C p.kind) (paintShape p)) :=
  fixedValue C _ _ (geometricTerms h)

theorem geometricCycle_start {q : Paint []} (hq : MatchesPaint C q) :
    ∃ z : Factors C q, geometricCycle hq = z.val := by
  obtain ⟨z,hz⟩ := paintStart_single hq
  exact ⟨z,by rw [geometricCycle,geometricTerms_start,hz,fixedValue,dataValue_single]⟩

theorem geometricCycle_step (hp : MatchesPaint P t) (hc : MatchesPaint C t.tail) :
    geometricCycle hp = fixedValue P _ _ (paintLift hp hc (geometricTerms hc)) := by
  rw [geometricCycle,geometricTerms_step hp hc]

theorem geometricCycle_test (u : Expansion C p) :
    geometricCycle h = fixedValue C _ _ u ↔ p.cycle = fixedMarks h.1 _ u := by
  rw [geometricCycle,fixedValue_eq_iff h.1,geometricTerms_marks]

end BMSZ.Homogeneous
