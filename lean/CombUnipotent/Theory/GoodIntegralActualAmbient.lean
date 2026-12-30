import CombUnipotent.Theory.GoodIntegralActualLowerHaar
import CombUnipotent.Theory.GoodIntegralInducedChosen

/-! # From the two Haar forms to Theorem 2.1 with native centers -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
open OscillatorChoice.Rallis
open OscillatorChoice OscillatorChoice.SignatureData

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable [LocalAssumptions (core D)]

def UpperHaar : Prop :=
  ∀ (i : Index (forms b).stages) (k : Source (program (forms b).stages i.p i.hd)),
    let P := program (forms b).stages i.p i.hd
    let F := (actualChoices b i).a.Z.family
    let a := SiegelVacuum.upper P.setup k F
    Conclusion (F.d k).ambient ∧
    UnitaryForm (fun g ↦ residual (F.d k).ambient g) (Average.haar (F.d k) a) ∧
    ∀ x, 0 < (SiegelVacuum.average (F.d k) a x (bar x)).re ↔
      x ∉ relations (Symplectic.source (F.d k).ambient)

omit [LocalAssumptions (core D)] in
theorem upper_haar : UpperHaar b :=
  fun i k ↦ ⟨test_upper b _ i k,test_haar b _ i k,test_strict b _ i k⟩

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (C : NativeCenters b hAtlas t h (actualChoices b))
  (c : CharacterCycles b hAtlas t h (actualChoices b))

abbrev ambientList := combined b hAtlas t h (actualChoices b)
  (nativeFrames b hAtlas t h (actualChoices b) C) c

omit [LocalAssumptions (core D)] in
theorem no_rallis :
    (core D).siegel = ∅ ∧
    (ambientList b hAtlas t h C c).siegel = ∅ := ⟨rfl,rfl⟩

variable [LocalAssumptions (ambientList b hAtlas t h C c)]

/-- Both Haar radicals and the conclusion of Theorem 2.1.
Neither boundary distributions nor residual families are inputs. -/
theorem ambient (d : ∀ i, CompactConditions (actualChoices b i).problem) :
    let F := actualChoices b
    let f := nativeFrames b hAtlas t h F C
    let a := criteria_of_conditions b d
    let _ := for_scope b hAtlas t h F f c
    let _ := for_geometry b hAtlas t h F f c
    let _ := a.assumptions b hAtlas t h F
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧
    Result b hAtlas t h F (Comparisons.of_selected b hAtlas t h F f c (a.compact b F)) := by
  exact ⟨upper_haar b,lower_haar b,
    (tested b hAtlas (upper_models b) t h (nativeFrames b hAtlas t h _ C) c (criteria_of_conditions b d)).2⟩

end BMSZ.Theory.GoodIntegral.Actual
