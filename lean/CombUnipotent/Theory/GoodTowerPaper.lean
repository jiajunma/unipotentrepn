import CombUnipotent.Theory.TypeAPacketMatch
import CombUnipotent.Theory.GoodTowerAtlas
import CombUnipotent.Theory.PaperRepresentatives

/-! # The irreducible representatives of the paper -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

theorem paper {T : Tower} (A : Atlas T) (s : Kind) (z : Signs) :
    Paper.Atlas T s z (A s z).cw where
  mem := (A s z).member
  complete := GoodTower.complete A s z
  separate a b ha hb := (A s z).separate a ha.1 b hb.1

end BMSZ.Theory.GoodTower
