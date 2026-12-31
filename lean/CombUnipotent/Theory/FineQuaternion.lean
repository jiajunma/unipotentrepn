import CombUnipotent.Theory.FineQuaternionPoint

/-! # Pure quaternionic comparison from one ordinary pair of section spaces -/

noncomputable section

namespace BMSZ.Theory.FineQuaternion
open BMSZ.Orbit
open FineSections (toParabolic)
open GoodUnitary (Slots)
open CharacterSpace
open scoped Classical

open Analysis (Kind)
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands CharacterSpace
open Counting Counting.BlockSigns
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {L : A.Linear} {b : BadModel D h L}
variable {G M J : Type} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Tower} {C : Charts T} {P : WallProduct} {q : Standards P}
    {r : SmallStandards D q J M G}

/-- The single quaternionic input. All groups, actions and compact
coordinates agree with those used by the character comparison. -/
structure Data (C : Charts T) (b : BadModel D h L) (r : SmallStandards D q J M G) where
  field : quaternionic s = true
  index : J
  ind : Action G
  ordinary : (r.linear.π index,ind) ∈ r.p.models
  packet : Set P.U
  connected : Connected D packet (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s) .I
  family : ParabolicFamily D C (BadGroup.orbit h) (BadGroup.sign xs s) L
  registered : family.Registered
  unit : C.Residual (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s)
  closed : r.p.target.ClosedUnderSubobjects
  cw : ind ∈ r.p.target.cw
  reg : ∀ X ∈ r.p.target.cw, FineExterior.Regular r.p.K.subtype X
  stages : Stages r.p (GLUnitary.parabolic L.quaternionic L.rows)
    (family.linear.rep (point b field)) (r.linear.π index) ind

namespace Data
variable (d : Data C b r) [CompactSpace r.p.K] [SecondCountableTopology r.p.K]

def compact : FineExterior.Family r.p.target := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact (FineMatrix.Native.compactData r.p.K d.reg).spherical

theorem picture : FineExterior.Model d.ind d.compact := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := group L.quaternionic L.rows
  let := hausdorff L.quaternionic L.rows
  exact d.stages.spherical (FineMatrix.Native.compactData r.p.K d.reg) (FineQuaternion.closed _ _)

/-- The same linear packet, unipotent family and ordinary pair as in
the constant term computation. No Cartan series or Vogan label is
used for this branch. -/
def sections : PureSections C b r where
  tag := ⟨fun _ ↦ d.index,fun x y _ ↦ (point_eq b d.field x).trans (point_eq b d.field y).symm⟩
  ind _ := d.ind
  ordinary _ := d.ordinary
  packet := d.packet
  connected := d.connected
  family := d.family
  registered := d.registered
  unit := d.unit
  compact := d.compact
  pictures _ := d.picture
  stages := Or.inl ⟨d.field,d.closed,fun _ ↦ d.cw⟩

end Data

theorem target (hq : quaternionic s = true) : BadGroup.kind s = .Dstar := by
  cases s <;> first | rfl | contradiction

/-- The native compact group of the actual quaternionic stage gives
both compactness and second countability. -/
def onStage {S : Stage} {u : SmallStandards D q J M S.G}
    (d : Data C b u) (hk : u.p.K = S.native.K) : PureSections C b u := by
  letI : CompactSpace u.p.K := hk.symm ▸ S.native.compact
  letI : SecondCountableTopology u.p.K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact d.sections

end BMSZ.Theory.FineQuaternion
