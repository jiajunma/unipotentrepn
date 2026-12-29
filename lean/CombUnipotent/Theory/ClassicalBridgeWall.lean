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
attribute [local instance] SiegelRegistered.assumptions

open GoodRows

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (k : Parameter) (w : WallAt b hAtlas k)
    (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

variable (c : Cycles b hAtlas k w t h) (v : CharacterTests (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h))

def residual :=
  { requests b hAtlas k w t h c v with packets := ∅, restrictions := ∅ }

theorem residual_domains :
    let E := residual b hAtlas k w t h c v
    E.packets = ∅ ∧ E.restrictions = ∅ ∧ E.siegel = ∅ ∧ E.parabolics = ∅ ∧
    E.scalarSeries = ∅ ∧ E.principalGroups = ∅ ∧
    (∀ G : Type, ∀ [_root_.Group G], E.characters G = ∅) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ ↦ rfl⟩

variable (a : LocalAssumptions (residual b hAtlas k w t h c v))

include a in
/-- Recover the hypotheses needed to form the actual wall before
asking for any information about its connected translation problem. -/
theorem initial : LocalAssumptions (core (plain b)) := by
  exact (basic_iff b).mpr ⟨fun s z u ↦ a.duflo _ (AlgebraAt.group s z u),
    fun s z ↦ a.smoothFinite _ ⟨s,z,rfl⟩⟩

def onEvaluation {U : Type} (e : BoundaryData k U) : Prop :=
  WallSource e.packet ∧ ∀ R ∈ e.indexTwo, R.CliffordTheory

variable (j : letI := initial b hAtlas k w t h c v a
              onEvaluation k w.evaluation)

include j in
theorem restore_wall : LocalAssumptions (requests b hAtlas k w t h c v) := by
  obtain ⟨hc,hf,hg⟩ := j.1.rules
  refine {a with clifford := ?_,regularCharacters := ?_,familyOrder := ?_,geometricCut := ?_}
  · rintro R ⟨_,hR⟩
    exact j.2 R hR
  · rintro _ ⟨_,rfl⟩
    exact hc
  · rintro _ ⟨_,rfl⟩
    exact hf
  · rintro _ ⟨_,rfl⟩
    exact hg

variable (r : ∀ R ∈ (regularInputs b hAtlas k w t h c v).principalGroups, Ordinary R)

theorem theorem_2_1_wall :
    ConclusionAt (onWall b hAtlas k w) hAtlas (differential b hAtlas k w t) (weak b hAtlas k w h) c k
      (z := recoverRegular b hAtlas k w t h c v (recover_regular b hAtlas k w t h c v
        (restore_wall b hAtlas k w t h c v a j) r)) :=
  theorem_2_1 b hAtlas k w t h c v (restore_wall b hAtlas k w t h c v a j) r

end BMSZ.Theory.GoodIntegral.Actual.ClassicalBridge
