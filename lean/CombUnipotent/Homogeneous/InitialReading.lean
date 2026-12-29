import CombUnipotent.Homogeneous.InitialAction
import CombUnipotent.MYD.StarMarkEquiv

/-! # The positive marking of the initial line -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]

open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic

variable (hb : Realizes C b)
  (hz : Analysis.RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2)
  (h : finrank ℂ V ≤ 1)

open Orbit.MYD _root_.ILS

variable {Y : SYD} {i : (orbitRanks C xs).points}

def initialReading (x : Module.End ℂ V) (Y : SYD) :
    Reading (dataCover C b) x (positive Y) (SquareRoot.root C b) (initialDatum hz h x).action where
  support := ∅
  power _ _ := 0
  zero := fun _ _ _ ↦ rfl
  formula := by
    intro g hg
    rw [Finset.prod_empty,mul_one]
    exact initial_character hg
  marked := by
    intro n a _ _
    rw [zpow_zero]
    apply Eq.symm
    apply signBit_survive.mpr
    rw [cell,positive_rows]
    split <;> exact Int.natCast_nonneg _

def initialLine (i : (orbitRanks C xs).points) : fixedPoints C b xs :=
  classicalDatum (dataCover_classical C b) hb xs
    ⟨i,initialDatum hz h ((orbitRanks C xs).matrix i)⟩

theorem initialLine_marks (ht : SYD.Typed b Y)
    (hf : Fits C ((orbitRanks C xs).matrix i) (positive Y)) :
    fixedMarks hb xs (Finsupp.single (initialLine hb hz h i) 1) = generator (positive Y) := by
  rw [fixedMarks,initialLine,dataMarks_single,generator]
  let J := (orbitRanks_placed C xs).index (dataCover C b)
  exact congrArg (fun a => Finsupp.single a (1 : ℤ))
    (Cycle.Datum.independent hb (J.slice i) ((orbitRanks C xs).column i i.prop).nilpotent
      (dataCover_correction C b) _ (initialReading hz h _ Y) hf (positive_typed ht))

include hb in
theorem initial_orbit (ht : SYD.Typed b Y) (hp : SYD.HasShape Y xs)
    (hs : SYD.sig Y = C.gradingSignature) :
    ∃ i : (orbitRanks C xs).points, Fits C ((orbitRanks C xs).matrix i) (positive Y) := by
  apply marking_orbit hb (positive_typed ht) <;> rwa [positive_unmark]

end BMSZ.Homogeneous
