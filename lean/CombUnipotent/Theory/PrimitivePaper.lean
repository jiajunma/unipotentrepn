import CombUnipotent.Theory.PrimitiveUnion
import CombUnipotent.Theory.ParabolicTable

/-! # Theorem 2.1 on the class defined by the vanishing in (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual Topology

variable {T : Tower} {C : Charts T} {S : Stage} {a : T.A} {s : Kind} {z : Signs}
    {u : Position C S s z} {X : Smooth S}
variable {D : LocalData} [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)] {K : Set S.R}

/-- The fixed representative occurring in the special unipotent set (2.2). -/
def Position.packet (u : Position C S s z) (K : Set S.R) : UnipotentPacket where
  G := T.G s z
  U := {a : T.A // u.Killed K a}
  rep x := T.rep s z x.val

/-- Ideal information on the actual group, independent of any choice of
representation. In the fixed-pair case the two counting identifications
are supplied separately on the same group. -/
inductive FullIdeal (D : LocalData) (u : Position C S s z) : Set S.R → Prop where
  | single (p : SingleIdeal S) : FullIdeal D u S.ideal
  | fixed {C' : Charts T} (p : u.FixedPair C') (o : OrientedPair D C C' S.rows s z) :
    FullIdeal D u p.both

namespace FullIdeal
variable (k : FullIdeal D u K) (r : u.Differentiated)
include k r

omit hUnitaryFair hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells hLands hBarbasch
  in
theorem identifies (a : T.A) : u.Killed K a ↔ C.Belongs S.rows s z a := by
  cases k with
  | single p => exact Position.killed_belongs r p a
  | fixed p o => exact (p.union r a).trans (o.whole a)

def classes : (u.packet K).U ≃ C.Unip S.rows s z :=
  Equiv.subtypeEquivRight (k.identifies r)

omit hUnitaryFair hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells hLands hBarbasch
  in
theorem acts (x : (u.packet K).U) :
    T.rep s z (k.classes r x).val = (u.packet K).rep x := rfl

variable {h : DualOrbit S.rows (root s)} (g : ConstructionModel D C)
    (m : ParabolicInput D C h z)
include g m

omit hUnitaryFair hTopCells hLands hBarbasch in
theorem classification :
    Nonempty (Induced h z ≃ (u.packet K).U) ∧
      Construction.count? S.rows s z = some (Nat.card (u.packet K).U) ∧
        ∀ x : (u.packet K).U, UnitaryLift.Unitarizable ((u.packet K).rep x) := by
  obtain ⟨⟨f⟩,hc,hu⟩ := m.classification g
  refine ⟨⟨f.trans (k.classes r).symm⟩,hc.trans (congrArg some (Nat.card_congr (k.classes r)).symm),?_⟩
  exact fun x ↦ hu (k.classes r x)

/-- Special unipotence is stated here by vanishing of the operators
in the ideal. The proof does not require equality of annihilators
as an additional hypothesis on the given class. -/
theorem form (q : u.Regular a) (hi : T.Irr s z a)
    (hg : Genuine S.native.defining (u.action a))
    (hk : ∀ r ∈ K, ∀ x, q.d r x = 0) :
    ∃ Q : Hermitian (T.rep s z a).V,
      Continuous (fun v : (T.rep s z a).V × (T.rep s z a).V ↦ Q.B v.1 v.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (l : T.G s z) x y,
        Q.B ((T.rep s z a).act l x) ((T.rep s z a).act l y) = Q.B x y :=
  m.form g ⟨a,(k.identifies r a).mp ⟨hi,hg,q,fun _ hx ↦ hk _ hx⟩⟩

end FullIdeal

end BMSZ.Theory
