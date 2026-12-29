import CombUnipotent.Theory.TypeAPacketMatch
import CombUnipotent.Theory.QuotientKernel
import CombUnipotent.Theory.ActionMatch
import CombUnipotent.Theory.GoodCoinvariantLength

/-! # Transport exact sequences to chosen smooth representatives -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace UnitaryLift.ShortExact
open GoodTower
variable {G : Type} [Group G] {U X X' Y Y' : Action G}

def across (e : ShortExact U X Y) (a : Action.Match X X') (b : Action.Match Y Y') :
    ShortExact U X' Y' :=
  GoodCoinvariant.exactSequence e (.refl _) a b

end UnitaryLift.ShortExact

end BMSZ.Theory
