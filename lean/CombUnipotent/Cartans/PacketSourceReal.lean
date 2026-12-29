import CombUnipotent.Cartans.PacketSourceTensor

/-! # Recognizing the real singular block from simple annihilators -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit


open Module Wall

variable {P : Packet} (D : P.Rows)

/-- Identify the target by its actual annihilator variety in the full
block, and read the selected coordinates of evaluation. There is no
support condition on the matrix of that evaluation in these inputs. -/
structure Uncut where
  basis : Basis P.basis ℂ P.cut.V
  ν : D.highest.L
  full : FullBlock D.chart D.b ν
  target : P.U ↪ full.irr
  read (x : P.cut.V) : P.ev x =
    extract full.simple (Pi.basisFun ℂ P.U) target (D.chart.level ν (D.selected.inc x))
  extremal : Extremal D.chart P.φ ν
  stabilizer : Stabilizer D.highest.A P.φ P.simple ν
  X : (Σ z, (D.data z).I) → Fibre D.highest.R
  Y : Vertex D → Fibre D.highest.R
  irr : full.irr → Fibre D.highest.R
  nonzero (u) : Nontrivial (irr u).V
  value (i) : D.chart.value ν (D.b i) = 0 → Subsingleton (X i).V
  realize (i u) : D.chart.level ν (D.b i) = full.simple u → (X i).ann = (irr u).ann
  regular (i) : (X i).ann = (Y (D.highest.a i)).ann
  descent (k) : Subsingleton (Y k).V →
    ∃ j, P.simple j ∈ Set.range P.φ ∧ Subsingleton ((atRoot D j).Y k).V
  V : Type
  symbol : D.highest.R → V → ℂ
  orbit : P.Ω → Set V
  S : Set V
  joseph (k) : Nontrivial (Y k).V → zeros symbol (Y k).ann = orbit (family D k)
  selected (u) : u ∈ Set.range target ↔ zeros symbol (irr u).ann ⊆ S
  allowed (l) : P.allowed l ↔ ∃ s, P.special s ∧ P.family l = P.family s ∧ orbit (P.family s) ⊆ S

namespace Uncut

variable {D} (U : Uncut D)

theorem variety (i : Σ z, (D.data z).I) (u : U.full.irr)
    (he : D.chart.level U.ν (D.b i) = U.full.simple u) :
    P.allowed (D.highest.label i) ↔ u ∈ Set.range U.target := by
  have hr : (U.irr u).ann = (U.Y (D.highest.a i)).ann :=
    (U.realize i u he).symm.trans (U.regular i)
  rw [U.allowed,U.selected,hr,U.joseph _ (nonzero_of_ann hr (U.nonzero u))]
  change _ ↔ U.orbit (P.family (D.highest.label i)) ⊆ U.S
  constructor
  · rintro ⟨s,_,hs,h⟩
    rwa [hs]
  · exact fun h ↦ ⟨_,D.highest.special i,rfl,h⟩

theorem square (x : P.cut.V) :
    D.chart.level U.ν (D.selected.inc x) =
      includeBasis (Pi.basisFun ℂ P.U) U.full.simple U.target (P.ev x) := by
  suffices he : D.chart.level U.ν ∘ₗ D.selected.inc.toLinearMap =
      includeBasis (Pi.basisFun ℂ P.U) U.full.simple U.target ∘ₗ P.ev from
    LinearMap.congr_fun he x
  apply D.selected.basis.ext
  intro i
  change D.chart.level U.ν (D.selected.inc (D.selected.basis i)) =
    includeBasis _ _ _ (P.ev (D.selected.basis i))
  rw [U.read,D.selected.basis_apply]
  by_cases hz : D.chart.value U.ν (D.b (D.toFull i)) = 0
  · have h0 : D.chart.level U.ν (D.b (D.toFull i)) = 0 := Subtype.ext hz
    rw [h0,map_zero,map_zero]
  obtain ⟨u,hu⟩ := U.full.value _ hz
  have ha : P.allowed (D.highest.label (D.toFull i)) := by
    rw [D.label]
    exact i.1.property
  obtain ⟨v,rfl⟩ := (U.variety _ _ hu).mp ha
  rw [hu,extract_on,includeBasis_apply]

def input : D.RegularInput where
  indexEquiv := D.selected.basis.indexEquiv U.basis
  block := ⟨U.ν,U.full,U.target,U.square,U.variety⟩
  extremal := U.extremal
  stabilizer := U.stabilizer
  X := U.X
  Y := U.Y
  value := U.value
  regular := U.regular
  descent := U.descent

/-- The regular and one-wall inputs use the same principal symbol and
family varieties as on the actual singular block. -/
structure RegularFacts : Prop where
  regular (k) : zeros U.symbol (D.highest.comparison.B k).ann = U.orbit (family D k)
  ordinary (j k) : zeros U.symbol ((atRoot D j).B k).ann = U.orbit (family D k)
  wall (j k) : Nontrivial ((atRoot D j).Y k).V →
    zeros U.symbol ((atRoot D j).Y k).ann = U.orbit (family D k)
  vanish (j k) : Subsingleton ((atRoot D j).Y k).V →
    rightAction D (P.simple j) (D.highest.c k) = -D.highest.c k
  tensor (j k) (h : Nontrivial ((atRoot D j).Y k).V) :
    zeros U.symbol ((atRoot D j).highFormula k h).T.ann ⊆
      zeros U.symbol ((atRoot D j).Y k).ann

def geometry (T : Translation U.input) (M : T.out.Maximal)
    (F : U.RegularFacts) (hs : U.S = zeros U.symbol (U.Y M.t).ann) : Geometry M where
  V := U.V
  symbol := U.symbol
  orbit := U.orbit
  cut l := by rw [U.allowed,hs]; rfl
  regular := F.regular
  singular := U.joseph _ M.alive_top
  ordinary := F.ordinary
  wall := F.wall
  vanish := F.vanish
  tensor := F.tensor

theorem count (T : Translation U.input) (M : T.out.Maximal)
    (F : U.RegularFacts) (hs : U.S = zeros U.symbol (U.Y M.t).ann)
    (C : Cells D) (hh : (U.geometry T M F hs).Hotta C)
    (dual : ∀ z, Nonempty (P.DualCell z)) (formula : D.Formula) :
    Nat.card P.U = Counting.count P.xs P.s P.z P.i :=
  T.count M (U.geometry T M F hs) C hh dual formula

end Uncut

end BMSZ.Theory.Packet.Source
