import CombUnipotent.Theory.GoodIntegralActualModels
import CombUnipotent.Theory.GoodIntegralOscillatorAll

/-! # Haar positivity using just the tested pairs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

open OscillatorChoice OscillatorChoice.SignatureData
variable [LocalAssumptions (core D)] (w : Tests b)
  (i : Index (forms b).stages)
  (k : Source (program (forms b).stages i.p i.hd))

theorem test_upper :
    OscillatorChoice.Rallis.Conclusion ((standard b w i).a.Z.d k).ambient :=
  (initial b i).on_member k (w i k)

theorem test_haar :
    let P := program (forms b).stages i.p i.hd
    let F := (standard b w i).a.Z.family
    UnitaryForm (fun g ↦ OscillatorChoice.Rallis.residual (F.d k).ambient g)
      (OscillatorChoice.Rallis.Average.haar (F.d k) (SiegelVacuum.upper P.setup k F)) := by
  let P := program (forms b).stages i.p i.hd
  let F := (standard b w i).a.Z.family
  exact OscillatorChoice.Rallis.Average.unitary_of_admissible _ _ (F.phase k) (test_upper b w i k)
    (OscillatorChoice.Rallis.admissible_of_model (F.d k) (F.phase k)
      ((initial b i).problem k).appears (w i k))

theorem test_strict (x : Model ((standard b w i).a.Z.n k)) :
    let P := program (forms b).stages i.p i.hd
    let F := (standard b w i).a.Z.family
    0 < (SiegelVacuum.average (F.d k) (SiegelVacuum.upper P.setup k F) x (bar x)).re ↔
      x ∉ relations (Symplectic.source (F.d k).ambient) :=
  OscillatorChoice.Rallis.Average.strict_of_unitary _ _ (test_haar b w i k) x

end BMSZ.Theory.GoodIntegral.Actual
