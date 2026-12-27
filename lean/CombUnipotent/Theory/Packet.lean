import CombUnipotent.Cartans.RepresentativeIff

/-! # Classical input statements for one coherent continuation problem -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.Symbols Counting.JInduction Counting.Continuation
open scoped Classical

/-- A fixed orbit, real form and coset, with its two coherent modules.
G is the integral Weyl group and H the weight stabilizer. The Lie group
enters through the specified translation and Cartan data. -/
structure Packet where
  xs : DualPart
  s : Kind
  z : Signs
  i : Branch
  orbit : DualOrbit xs (root s)
  form : Form xs s z
  G : Type
  H : Type
  [group : Group G]
  [stab : Group H]
  [fg : Finite G]
  [fh : Finite H]
  φ : H →* G
  coordinates : Coordinates φ xs s
  L : Type
  [labels : Fintype L]
  res : Resolution G L
  allowed : L → Prop
  whole : FDRep ℂ G
  cut : FDRep ℂ G
  U : Type
  [irreds : Fintype U]
  basis : Type
  ev : cut.V →ₗ[ℂ] (U → ℂ)
  C : Type
  [hc : Fintype C]
  cells : C → FDRep ℂ G
  attached : C → L
  J : Type
  simple : J → G
  ε : G →* ℂ
  Ω : Type
  [order : PartialOrder Ω]
  family : L → Ω
  special : L → Prop
  table : Cartans.OrbitTable G

attribute [instance] Packet.group Packet.stab Packet.fg Packet.fh
  Packet.labels Packet.irreds Packet.hc Packet.order

namespace Packet
variable (P : Packet)

theorem incl : Function.Injective P.φ := by
  intro k l h
  have he := congrArg P.coordinates.ambient h
  rw [P.coordinates.square,P.coordinates.square] at he
  exact P.coordinates.stabilizer.injective
    (Prod.ext (Subgroup.inclusion_injective (subgroup_le _) (Prod.mk.inj he).1)
      (Subgroup.inclusion_injective (subgroup_le _) (Prod.mk.inj he).2))

/-- Computed from the resolution in the specified root coordinates. -/
def code : P.L → Symbols.Labels := P.coordinates.code P.res P.i

/-- Translation and the basal rule of Lemma 4.7. -/
def Translation : Prop :=
  ∃ e : Evaluation ((realize P.cut).comp P.φ) P.basis P.U (P.U → ℂ),
    e.ev = P.ev ∧ e.irr = Pi.basisFun ℂ P.U

/-- The full and associated-variety cell filtrations, with the specified
attached labels. -/
def Filtration : Prop :=
  Nonempty (ByCells (realize P.whole) P.cells) ∧
  Nonempty (ByCells (realize P.cut)
    (fun c : {c // P.allowed (P.attached c)} ↦ P.cells c.val))

/-- The classical family and sign data. Membership in the geometric
cutoff is monotone in the two-sided order. -/
def FamilyOrder : Prop :=
  (∃ F : Families P.res P.simple P.ε P.Ω, F.family = P.family ∧ F.special = P.special) ∧
    ∀ a b, P.family a ≤ P.family b → P.allowed a → P.allowed b

/-- Reflection matrices, Goldie polynomials, edge transport and the
classical connectivity theorem. Proposition 4.17 is a consequence. -/
structure CellData (X : FDRep ℂ P.G) (a : P.L) where
  I : Type
  [basisSize : Fintype I]
  [inhabited : Nonempty I]
  Z : Type
  [leftCells : Fintype Z]
  K : Type
  [doubleSize : Finite K]
  E : Type
  doubleCell : FDRep ℂ P.G
  moves : Edges I Z E
  connected : moves.Connected
  realGraph : Graph P.simple P.ε (realize X) I
  complexGraph : Graph P.simple P.ε (realize doubleCell) K
  goldie : Goldie complexGraph (P.res.action a) Z
  descents (j : I) : realGraph.descent j = goldie.desc (moves.left j)

attribute [instance] CellData.basisSize CellData.inhabited CellData.leftCells CellData.doubleSize

def Associated (X : FDRep ℂ P.G) (a : P.L) : Prop :=
  P.special a ∧
  (∀ l, P.res.mult (realize X) l ≠ 0 → P.family a ≤ P.family l) ∧
    Nonempty (P.CellData X a)

/-- The two one-sided occurrence bounds and the classical cell data,
with a weak Vogan dual as in Definition 4.20 for each cell. -/
def WeakDuals : Prop :=
  ∀ c, P.Associated (P.cells c) (P.attached c) ∧
    ∃ (X : FDRep ℂ P.G) (b : P.L), P.Associated X b ∧
      Nonempty ((realize X).Equiv (Wreath.twist P.ε (realize (P.cells c))))

/-- Restriction in the specified coordinates. -/
def Labeling : Prop :=
  ∃ T : Catalogue P.res P.φ P.orbit P.i, T.code = P.code

theorem labeling : P.Labeling :=
  ⟨P.coordinates.catalogue P.res P.orbit P.i,rfl⟩

/-- The geometric part of Proposition 3.33, with the symbol cutoff. -/
def GeometricCut : Prop :=
  ∀ l p q a b, P.code l = Continuation.name P.xs P.s p q a b →
    weight P.res P.φ l ≠ 0 → (P.allowed l ↔ Match P.xs P.s p q)

/-- Theorem 4.5 restricted to the integral subgroup. -/
def Standard : Prop := P.table.Standard (realize P.whole)

/-- The real parameter lists as signed sets for the integral Weyl group. -/
def CartanParameters : Prop := P.table.Parameters P.coordinates.ambient P.orbit P.i P.z

/-- Choose real representatives, identify their stabilizers and check the signs there. -/
def CartanRepresentatives : Prop :=
  P.table.Representatives P.coordinates.ambient P.orbit P.i P.z

theorem representatives_iff : P.CartanRepresentatives ↔ P.CartanParameters :=
  Cartans.OrbitTable.representatives_iff

/-- Group the real Cartan orbits by inducing data before selecting a simple. -/
def CartanSources : Prop := P.table.Sources P.coordinates.ambient P.orbit P.i P.z

theorem sources_of_parameters (hp : P.CartanParameters) : P.CartanSources :=
  Cartans.OrbitTable.Parameters.sources hp

/-- The resulting comparison with the labelled charts. -/
def CartanCharts : Prop := P.table.Layout P.res P.code P.orbit P.i P.z

theorem charts_of_sources (hs : P.CartanSources) : P.CartanCharts :=
  Cartans.OrbitTable.Sources.layout P.orbit P.i P.res (D := P.coordinates) hs

end Packet

end BMSZ.Theory
