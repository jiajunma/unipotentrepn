import CombUnipotent.Annihilator.SeriesRayModes
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Coordinate tests on finite exponential sums

Use real logarithmic coordinates and complex coefficients. Each pair in
the list specifies a coordinate and one root of the even differential
test. Repetitions are retained.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι κ : Type}

/-- Vary one real logarithm, holding all other coordinates fixed. -/
def rayShift (i : ι) (u : ι → ℝ) (t : ℝ) (j : ι) : ℝ :=
  u j + if i = j then t else 0

/-- A second derivative in the chosen axis minus the squared parameter. -/
def rayStep (p : ι × ℂ) (F : (ι → ℝ) → ℂ) (u : ι → ℝ) : ℂ :=
  deriv (deriv (fun t : ℝ ↦ F (rayShift p.1 u t))) 0 - p.2 ^ 2 * F u

/-- Apply every indicated differential factor, starting at the end of the list. -/
def raySteps (ps : List (ι × ℂ)) (F : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  ps.foldr rayStep F

/-- The factor picked up by an exponential term. -/
def rayRootValue (x : ι → ℝ) (p : ι × ℂ) : ℂ :=
  (x p.1 : ℂ) ^ 2 - p.2 ^ 2

/-- A list of factors acts on one exponential through this product. -/
def rayEigenvalue (ps : List (ι × ℂ)) (x : ι → ℝ) : ℂ :=
  (ps.map (rayRootValue x)).prod

/-- All tests for one axis in the order supplied. -/
def rayAxisTests (ls : List ℂ) (i : ι) : List (ι × ℂ) :=
  ls.map fun z ↦ (i,z)

/-- The even polynomial in (S5) evaluated at a single frequency. -/
def raySymbol (ls : List ℂ) (v : ℝ) : ℂ :=
  (ls.map fun z ↦ (v : ℂ) ^ 2 - z ^ 2).prod

variable [Fintype ι]

/-- Every log coordinate is tested against the same list of parameters. -/
def rayTests (ι : Type) [Fintype ι] (ls : List ℂ) : List (ι × ℂ) :=
  (Finset.univ : Finset ι).toList.flatMap (rayAxisTests ls)

/-- Apply the complete differential test of (S5) in every variable. -/
def rayTest (ls : List ℂ) (F : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  raySteps (rayTests ι ls) F

/-- The product of the symbols on the actual exponents. -/
def raySymbolProduct (ls : List ℂ) (x : ι → ℝ) : ℂ :=
  ∏ i, raySymbol ls (x i)

/-- A single exponential with a complex coefficient. -/
def rayAtom (x : ι → ℝ) (c : ℂ) (u : ι → ℝ) : ℂ :=
  c * ((Real.exp (rayPairing x u) : ℝ) : ℂ)

/-- A finite sum over the selected terms. -/
def rayExpSum (S : Finset κ) (x : κ → ι → ℝ) (c : κ → ℂ) (u : ι → ℝ) : ℂ :=
  ∑ j ∈ S, rayAtom (x j) (c j) u

end BMSZ.Counting.Continuation.AV.Packet
