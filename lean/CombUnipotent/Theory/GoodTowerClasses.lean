import CombUnipotent.Theory.GoodTowerGeometry
import CombUnipotent.Theory.GoodTowerSmooth

/-! # The explicit labels on genuine isomorphism classes -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {L : Stages} {b : Coordinates C L}
  {d : Components C A} (a : SmoothCategory A C)
  {S : Stage} {s : Kind} {z : Signs} {u : Position C S s z} {K : Set S.R}

namespace Families
variable (m : Families D W b (a.continuous_neg d)) (hc : C.models ⊆ D.cycleStages)
  (ht : T.FromPairs) (h₀ : W.ZeroSpace C) (o : OrbitInput S.rows (root s))
  (k : FullIdeal D u K)

/-- All counting and central character comparisons use the original
scope. Only the choice of analytic rows was restricted. -/
def lift (z : Signs) : Labels S.rows s z → C.Unip S.rows s z :=
  (m.model hc ht a.seed h₀).packet.lift o z

theorem classified (f : Full D (C.Unip S.rows s z) S.rows s z) :
    C.Classification S.rows s z (m.lift a hc ht h₀ o z) (GoodPacket.prediction o z) :=
  (m.model hc ht a.seed h₀).packet.theorem_3_16 o z
    ht.source f

def classes : Labels S.rows s z → Paper.Classes (Paper.Special u (A s z).cw K) :=
  let r := a.differentiated u
  (Paper.other (paper A s z) r K).cls ∘ (k.classes r).symm ∘ m.lift a hc ht h₀ o z

omit hClifford in
/-- Before using the enumeration theorem, the lifted action is genuine,
satisfies the annihilator test and has the asserted cycle. -/
theorem entry (t : Labels S.rows s z) :
    let X := T.rep s z (m.lift a hc ht h₀ o z t).val
    C.Entry S.rows s z (m.lift a hc ht h₀ o z t).val (GoodPacket.prediction o z t) ∧
      ∃ h : Paper.Special u (A s z).cw K X,
        m.classes a hc ht h₀ o k t = Quotient.mk (Paper.iso _) ⟨X,h⟩ := by
  have r := a.differentiated u
  let x := (k.classes r).symm (m.lift a hc ht h₀ o z t)
  exact ⟨(m.model hc ht a.seed h₀).packet.theorem_3_16_a o z t,
    (Paper.other (paper A s z) r K).member x,rfl⟩

/-- The labelled map itself is a bijection onto the quotient of all
actual actions by continuous equivariant isomorphism. -/
theorem actual (f : Full D (C.Unip S.rows s z) S.rows s z) :
    Function.Bijective (m.classes a hc ht h₀ o k) ∧
    Construction.count? S.rows s z =
      some (Nat.card (Paper.Classes (Paper.Special u (A s z).cw K))) ∧
    ∀ X, Paper.Special u (A s z).cw K X → UnitaryLift.Unitarizable X := by
  have r := a.differentiated u
  have p := Paper.other (paper A s z) r K
  have g := m.classified a hc ht h₀ o f
  exact ⟨p.bijective.comp ((k.classes r).symm.bijective.comp g.bijective),
    p.count_and_form (g.cardinal.trans (congrArg some (Nat.card_congr (k.classes r)).symm))
      (fun x ↦ g.unitary (k.classes r x))⟩

end Families

end BMSZ.Theory.GoodTower
