import CombUnipotent.Analysis.IntegralTenConstruction
import CombUnipotent.Analysis.IntegralTenTests

/-! # Selecting the actual signature and twist in the simultaneous comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
variable {S A : Stage} {x : ℕ}

def Stage.signs (S : Stage) : Signs := (S.sig.p,S.sig.q)

theorem Stage.row (S : Stage) : RowOK S.sig.kind S.signs :=
  (valid_iff.mp S.sig.valid).1

/-- Output twist by the negative-grade determinant in (3.16). -/
def outputMap (e : Bool) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if e then linearTwist 1 (-1) else LinearMap.id

def inputMap (b : Bool) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if b then linearTwist (-1) (-1) else LinearMap.id

theorem input_eq (v : MarkedCycle) (b : Bool) : inputMap b v = source v b := by
  cases b <;> rfl

/-- Data on the marked diagrams for one application of (4.22). -/
structure Program (S A : Stage) where
  orbit : DualPart
  dim : S.sig.dim = orbit.sum
  setup : Setup S.sig.kind orbit A.signs
  member : A.cycle ∈ fibreSpan S.sig.kind.dual (DualPart.momentDescent orbit (A.signs.1 + A.signs.2)) A.signs
  before : Bool
  after : Bool
  pre : before = true → S.sig.kind = .C ∨ S.sig.kind = .M
  post : after = true → S.sig.kind = .B ∨ S.sig.kind = .D
  step : S.cycle = outputMap after (liftMap S.sig.kind S.signs (source A.cycle before))
  visible : S.cycle ≠ 0

namespace Program
variable (P : Program S A)

def index : Signs × Bool := (S.signs,P.before)

theorem in_tests : P.index ∈ tests S.sig.kind P.orbit.sum := by
  have hp : S.signs.1 + S.signs.2 = P.orbit.sum := P.dim
  have hr := S.row
  have hb := P.pre
  rw [index,tests]
  split
  · rename_i ho
    have he : P.before = false := Bool.eq_false_iff.mpr (by
      intro h
      rcases hb h with h|h <;> simp [h,oddFree] at ho)
    rw [Finset.mem_product,mem_signatures,Finset.mem_singleton]
    exact ⟨⟨hp,by simpa [RowOK,ho] using hr⟩,he⟩
  · rename_i ho
    have he : S.signs.1 = S.signs.2 := by simpa [RowOK,ho] using hr
    rw [Finset.mem_product,Finset.mem_singleton]
    refine ⟨Prod.ext (by dsimp [eqPair]; omega) (by dsimp [eqPair]; omega),?_⟩
    split
    · rename_i h
      rw [Finset.mem_singleton,Bool.eq_false_iff]
      intro hi
      rcases hb hi with he|he <;> simp [h] at he
    · cases P.before <;> simp

theorem formula_eq :
    outputMap P.after (formula S.sig.kind P.orbit A.signs S.signs (source A.cycle P.before)) =
    S.cycle := by
  have h := test_data (q := A.signs) (v := A.cycle) (i := P.index) P.setup.part P.setup.star_even P.member P.in_tests
  exact (congrArg (outputMap P.after)
    (formula_good (q := A.signs) (p := S.signs) (v := source A.cycle P.before)
      P.setup.good P.setup.part h.1 h.2.1 h.2.2).1).trans P.step.symm

end Program

end InductionStep

end BMSZ.Analysis.SectionTen
