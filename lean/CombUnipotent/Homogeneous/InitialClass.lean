import CombUnipotent.Homogeneous.InitialFibre

/-! # The geometric initial class of Section 4.4 -/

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

open InductionStep _root_.ACResult

include hb hz h in
theorem initial_rep :
    ∃ i : (orbitRanks C (initialShape b)).points,
      Fits C ((orbitRanks C (initialShape b)).matrix i)
        (positive (initialRows b C.gradingSignature)) := by
  obtain ⟨ht,hp,hs⟩ := initialRows_spec hz (C.gradingSignature_sum.trans_le h)
  exact initial_orbit hb ht hp hs

def initialPoint : fixedPoints C b (initialShape b) :=
  let i := (initial_rep hb hz h).choose
  classicalDatum (dataCover_classical C b) hb _ ⟨i,startingDatum hb hz h i⟩

/-- The initial representation on the singleton orbit, with multiplicity one. -/
def initial : FixedData C b (initialShape b) := Finsupp.single (initialPoint hb hz h) 1

theorem initial_value :
    fixedValue C b (initialShape b) (initial hb hz h) =
      linePoint (dataCover_classical C b) (O := orbitRanks C (initialShape b))
        ⟨(initial_rep hb hz h).choose,startingDatum hb hz h _⟩ := by
  dsimp only [initial,initialPoint,fixedValue]
  rw [dataValue_single,classicalDatum_val]

theorem initial_nonneg (z : fixedPoints C b (initialShape b)) : 0 ≤ initial hb hz h z := by
  rw [initial,Finsupp.single_apply]
  split <;> simp

theorem initial_marks :
    fixedMarks hb _ (initial hb hz h) = originCycle b C.gradingSignature := by
  have hn := C.gradingSignature_sum.trans_le h
  let i := (initial_rep hb hz h).choose
  have ht := initialLine_marks hb hz h (initialRows_spec hz hn).1
    (initial_rep hb hz h).choose_spec
  rw [← initialRows_mark hz hn]
  by_cases he : b = .B ∧ C.gradingSignature.1 = 0
  · obtain ⟨hd,he'⟩ := initial_orthogonal hb he.1
    rw [ite_eq_left he,← ht]
    have hu := twistData_marks (dataCover_classical C b) hb hd he' 1 1 (dataCover_correction C b)
      (Finsupp.single (initialLine hb hz h i) 1)
    rw [twistData_single,initialLine,twistPoint_datum,pow_one] at hu
    simp only [initial,initialPoint,startingDatum,dite_eq_left he]
    exact hu
  rw [ite_eq_right he]
  simp only [initial,initialPoint,startingDatum,dite_eq_right he]
  exact ht

end BMSZ.Homogeneous
