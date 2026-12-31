import CombUnipotent.Theory.ClassicalBridge
import CombUnipotent.Cartans.PacketSource

/-! # A single ordinary continuation problem for an actual good wall -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.ClassicalBridge

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep

/-- Use a common highest weight realization in the translation and
Goldie rank comparisons. Neither family monotonicity nor a numerical
criterion for the cutoff is an input. -/
def WallSource (P : Packet) : Prop :=
  ∃ (D : P.Rows) (E : D.RegularInput) (B : Packet.Source.Out E) (m : B.Maximal)
    (A : Packet.Source.Geometry m) (C : Packet.Source.Cells D),
    A.Hotta C ∧ (∀ z, Nonempty (P.DualCell z)) ∧ Nonempty D.Formula

theorem WallSource.rules {P : Packet} (u : WallSource P) :
    P.RegularCharacters ∧ P.FamilyOrder ∧ P.GeometricCut := by
  obtain ⟨D,E,B,m,A,C,hh,hd,hf⟩ := u
  exact ⟨⟨D,⟨E⟩,hd,hf⟩,A.familyOrder C,A.geometricCut C hh⟩

open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

open GoodRows

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

variable (c : Cycles b hAtlas k w t h) (v : CharacterTests (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h))

def residual :=
  { requests b hAtlas k w t h c v with packets := ∅, restrictions := ∅ }

theorem residual_domains :
    let E := residual b hAtlas k w t h c v
    E.packets = ∅ ∧ E.restrictions = ∅ ∧ E.parabolics = ∅ ∧
    E.scalarSeries = ∅ ∧ E.principalGroups = ∅ ∧
    (∀ G : Type, ∀ [_root_.Group G], E.characters G = ∅) :=
  ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ ↦ rfl⟩

def onEvaluation {U : Type} (e : BoundaryData k U) : Prop :=
  WallSource e.packet ∧ ∀ R ∈ e.indexTwo, R.CliffordTheory

variable (j : onEvaluation k w.evaluation)

include j in
theorem restore_wall : WallTheorems b hAtlas k w := by
  obtain ⟨hc,hf,hg⟩ := j.1.rules
  exact ⟨hc,hf,hg,j.2⟩

variable [hPrimitive : Fact (LocalData.PrimitiveOn (wallScope b hAtlas k w t h))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (wallScope b hAtlas k w t h))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (wallFamilies b hAtlas k w t h c))]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn (regularInputs b hAtlas k w t h c v))]
  [hRegularTrace : Fact (LocalData.RegularTraceOn (regularInputs b hAtlas k w t h c v))]

theorem theorem_2_1_wall :
    let rules := (wall_iff b hAtlas k w).mpr (restore_wall b hAtlas k w j)
    let _ : Fact (LocalData.RegularCharactersOn (wallList b hAtlas k w)) := ⟨rules.1⟩
    let _ : Fact (LocalData.FamilyOrderOn (wallList b hAtlas k w)) := ⟨rules.2.1⟩
    let _ : Fact (LocalData.GeometricCutOn (wallList b hAtlas k w)) := ⟨rules.2.2.1⟩
    let _ : Fact (LocalData.CliffordOn (wallList b hAtlas k w)) := ⟨rules.2.2.2⟩
    let _ := recoverRegular b hAtlas k w t h c v
    WallConclusion b hAtlas k w t h c := by
  let rules := (wall_iff b hAtlas k w).mpr (restore_wall b hAtlas k w j)
  let _ : Fact (LocalData.RegularCharactersOn (wallList b hAtlas k w)) := ⟨rules.1⟩
  let _ : Fact (LocalData.FamilyOrderOn (wallList b hAtlas k w)) := ⟨rules.2.1⟩
  let _ : Fact (LocalData.GeometricCutOn (wallList b hAtlas k w)) := ⟨rules.2.2.1⟩
  let _ : Fact (LocalData.CliffordOn (wallList b hAtlas k w)) := ⟨rules.2.2.2⟩
  let _ := recoverRegular b hAtlas k w t h c v
  exact theorem_2_1 b hAtlas k w t h c v

end BMSZ.Theory.GoodIntegral.Actual.ClassicalBridge
