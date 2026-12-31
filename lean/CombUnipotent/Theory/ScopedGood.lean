import CombUnipotent.Theory.TowerFromPairs
import CombUnipotent.Theory.ScopedRows

/-! # Good-parity packets from the registered analytic and group models -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {T : Tower} {C : Charts T}
  {M : LiftPlan} {xs : DualPart} {s : Kind} {z : Signs}

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
/-- The actual row construction gives the realization used on the
good side of the Clifford-theoretic induction diagram. -/
theorem GoodPacket.realized (g : GoodPacket M C) (hs : T.SourceUnique)
    (h : OrbitInput xs (root s)) (z : Signs) :
    Realized h z (g.lift h z) := by
  unfold GoodPacket.lift
  split
  · rename_i hq
    exact Or.inr ⟨hq,StarSeries.weak C,g.star.diagram h hq z⟩
  · rename_i hq
    have hr := Bool.eq_false_iff.mpr hq
    exact Or.inl ⟨hr,T.A,g.r.comparison hs g.ordinary.cycles,Subtype.val,
      g.ordinary.formula h hr z⟩

/-- Stages, local models of the doubled integrals and the oscillator
tensor, with the indices of the classical results used at the rows.
No field prescribes an output class for a nonempty diagram. -/
structure ConstructionModel (D : LocalData)
    [Fact (LocalData.CharacterActionOn D)] [Fact (LocalData.PrimitiveOn D)] (C : Charts T) where
  stages : Stages
  rows : RegisteredPlan D stages
  tower : T.FromPairs
  scope : C.models ⊆ D.cycleStages
  comparison : TowerPlan rows.plan C

namespace ConstructionModel
variable (g : ConstructionModel D C) (h : OrbitInput xs (root s)) (z : Signs)

def packet : GoodPacket g.rows.plan C :=
  g.comparison.packet g.tower.closed (fun hu ↦ characterLaw_reset (g.scope hu))

def lift := g.packet.lift h z

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut in
theorem realized : Realized h z (g.lift h z) :=
  g.packet.realized g.tower.source h z

theorem theorem_3_16 (a : Full D (C.Unip xs s z) xs s z) :
    C.Classification xs s z (g.lift h z) (GoodPacket.prediction h z) :=
  g.packet.theorem_3_16 h z g.tower.source a

theorem theorem_2_4 (a : Full D (C.Unip xs s z) xs s z) :
    Function.Bijective (g.lift h z) :=
  (g.theorem_3_16 h z a).bijective

include g h in
theorem theorem_2_1_good (a : Full D (C.Unip xs s z) xs s z) :
    C.Unitarity xs s z := (g.theorem_3_16 h z a).unitary

end ConstructionModel

end BMSZ.Theory
