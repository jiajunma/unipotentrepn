import CombUnipotent.Analysis.NativeRallisFamily
import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedComparison
import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalTests

/-!
# The normalized Siegel decomposition on actual groups, JAMS 7.9

Only independence of characters on the large group is used here.
The vacuum criterion supplies simplicity for every upper and lower row.
The same block maps identify the lower family even at the endpoint.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  {L : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn L)]

def lower (P : SiegelProblem) (hc : P.s = .Cstar) (j : Lower P.xs) :=
  let Y := LowerFamily.Z P hc
  ((Y.d j).scalarPair (OscillatorChoice.standard (Y.phase j))).howePair

/-- Positive-dimensional lower pairs on the same blocks. -/
def LowerPairs (P : SiegelProblem) : Set GoodCoinvariant.Pair :=
  {Q | ∃ (hc : P.s = .Cstar) (j : Lower P.xs),
    0 < ((LowerFamily.Z P hc).H j).sig.dim ∧ lower P hc j = Q}

theorem endpoint (P : SiegelProblem) (hk : P.xs.sum = 2) : LowerPairs P = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro Q ⟨hc,j,hj,_⟩
  have h := (LowerFamily.Z P hc).size j
  omega

variable (P : SiegelProblem)
theorem smaller (hc : P.s = .Cstar) : LowerFamily.Tests P hc := by
  apply LowerFamily.tests_of_simple
  intro j
  let Z := LowerFamily.Z P hc
  exact ((Z.d j).rallis_simple_unitary (OscillatorChoice.standard (Z.phase j))
    (SiegelVacuum.lower Z P.setup P.factors.k hc j)).1.2

theorem decompose (r : CW.Images.Ordinary.characters P.R ∈ L.characters P.R.G) :
    P.Rallis :=
  CW.Images.Ordinary.comparison P r (smaller P)

namespace Rows
variable (Z : Rows s xs q A U R)

/-- All four decompositions on the normalized flag obtained from the blocks.
The upper simplicity and determinant data in the problem are constructed here. -/
theorem lemma_7_9
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : Z.problem.Rallis :=
  decompose _ r

theorem lemma_7_9_abc (hs : s ≠ .Cstar)
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : Z.problem.Rallis :=
  CW.Images.Ordinary.direct _ r hs

theorem lemma_7_9_two (hk : xs.sum = 2)
    (r : CW.Images.Ordinary.characters R ∈ L.characters R.G) : Z.problem.Rallis ∧
      LowerPairs Z.problem = ∅ :=
  ⟨Z.lemma_7_9 r,endpoint _ hk⟩

end Rows
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
