import CombUnipotent.Analysis.IntegralCycleFamilyDualSmooth
import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # Weak smoothness from the differential of the preceding row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Bar
open OpenCell.Closure OpenCell.Compact

variable {A : Stage} (X : Smooth A)

/-- The exponential parametrization of real one-parameter subgroups. For
the standard choice of generators these are exactly the real Lie directions
in the complexified enveloping algebra. -/
def Exponentials (A : Stage) : Prop :=
  ∀ d : ℝ → A.G, Direction d → ∃ r, A.dirs.curve r = d

/-- Translate the compatibility condition at zero to an arbitrary time. -/
theorem derivative (r : A.dirs.generators) (x : X.E) (L : X.E →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun u ↦ L (X.π (A.dirs.curve r u) x))
      (L (X.π (A.dirs.curve r t) (X.d r x))) t := by
  have h := X.compat r x (L.comp (X.π (A.dirs.curve r t)))
  have hs : HasDerivAt (fun u ↦ L (X.π (A.dirs.curve r (t+u)) x))
      (L (X.π (A.dirs.curve r t) (X.d r x))) 0 := by
    simp only [A.add,map_mul]
    exact h
  have ht : HasDerivAt (fun u ↦ L (X.π (A.dirs.curve r (t+u)) x))
      (L (X.π (A.dirs.curve r t) (X.d r x))) (t-t) := by
    rw [sub_self]
    exact hs
  simpa only [add_sub_cancel] using ht.comp_sub_const t t

theorem regular (r : A.dirs.generators) (x : X.E) (L : X.E →L[ℂ] ℂ) (n : ℕ) :
    ContDiff ℝ n (fun u ↦ L (X.π (A.dirs.curve r u) x)) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (derivative X r x L t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (derivative X r x L t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun u ↦ L (X.π (A.dirs.curve r u) x)) =
      fun u ↦ L (X.π (A.dirs.curve r u) (X.d r x)) from
        funext fun t ↦ (derivative X r x L t).deriv]
    exact ih (X.d r x)

theorem weak_on (h : Exponentials A) :
    letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
    WeakOn X.π {d | Direction d} := by
  intro d hd
  obtain ⟨r,rfl⟩ := h d hd
  exact fun x L ↦ regular X r x L 2

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
