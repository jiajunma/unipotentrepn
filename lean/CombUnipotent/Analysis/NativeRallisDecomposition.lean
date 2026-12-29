import CombUnipotent.Analysis.NativeRallisFamily
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedComparison
import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalTests

/-!
# The normalized Siegel decomposition on actual groups, JAMS 7.9

The scoped hypotheses concern ordinary Howe pairs and the independence of
characters on the large group. The list of lower pairs uses the same block maps,
and excludes the zero source. No decomposition is registered as an input.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  {L : LocalData} [LocalAssumptions L]

def lower (P : SiegelProblem) (hc : P.s = .Cstar) (j : Lower P.xs) :=
  let Y := LowerFamily.Z P hc
  ((Y.d j).scalarPair (OscillatorChoice.standard (Y.phase j))).howePair

/-- Only positive-dimensional sources need the ordinary pair inputs. -/
def LowerPairs (P : SiegelProblem) (L : LocalData) : Prop :=
  ∀ (hc : P.s = .Cstar) (j : Lower P.xs), 0 < ((LowerFamily.Z P hc).H j).sig.dim →
    lower P hc j ∈ L.howePairs

theorem endpoint (P : SiegelProblem) (hk : P.xs.sum = 2) (L : LocalData) : LowerPairs P L := by
  intro hc j hj
  have h := (LowerFamily.Z P hc).size j
  omega

variable (P : SiegelProblem) (m : LowerPairs P L)
include m in
theorem smaller (hc : P.s = .Cstar) : LowerFamily.Tests P hc := by
  apply LowerFamily.tests_of_simple
  intro j
  let Z := LowerFamily.Z P hc
  exact ((Z.d j).rallis_simple_unitary (OscillatorChoice.standard (Z.phase j))
    (SiegelVacuum.lower Z P.setup P.factors.k hc j) (m hc j)).1.2

include m in
theorem decompose (r : CW.Images.Ordinary.characters P.R ∈ L.characters P.R.G) :
    P.Rallis :=
  CW.Images.Ordinary.comparison P r (smaller P m)

namespace Rows
variable (Z : Rows s xs q A U R) (u : ∀ i, Z.upper i ∈ L.howePairs)

/-- All four decompositions on the normalized flag obtained from the blocks.
The upper simplicity and determinant data in the problem are constructed here. -/
theorem lemma_7_9 (v : LowerPairs (Z.problem u) L)
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : (Z.problem u).Rallis :=
  decompose _ v r

theorem lemma_7_9_abc (hs : s ≠ .Cstar)
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : (Z.problem u).Rallis :=
  Z.lemma_7_9 u (fun hc ↦ (hs hc).elim) r

theorem lemma_7_9_two (hk : xs.sum = 2)
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : (Z.problem u).Rallis :=
  Z.lemma_7_9 u (endpoint _ hk _) r

end Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
