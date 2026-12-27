import CombUnipotent.Theory.FinePureGeometry

/-! # The geometric model fixed before the real Cartan parameter -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : CharacterSpace G}
    {xs : DualPart} {s : Analysis.Kind} {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}

/-- One frame, one ordering of the blocks and one choice of cover
for the entire packet. The CW regularity concerns the compact action
on all objects, independently of the choice of induced sections. -/
structure Setup (A : CharacterSpace G) (xs : DualPart) (s : Analysis.Kind) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  space : ClassicalSpace V
  model : Model space G
  frame : Frame space (nb xs s)
  order : Fin (nb xs s) ≃ Slots (bad xs s)
  twist : Twist model frame order
  hc : model.Coefficients
  [compact : CompactSpace model.compact]
  [count : SecondCountableTopology model.compact]
  reg : ∀ X ∈ A.cw, FineExterior.Regular model.compact.subtype X

attribute [instance] Setup.add Setup.mod Setup.compact Setup.count

namespace Setup
variable (t : Setup A xs s)

def family : FineExterior.Family A := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact t.twist.family t.hc (FineMatrix.Native.compactData t.model.compact t.reg)

theorem models {P : GLPrincipal.Stages h a Y Z}
    (d : FineMaximal.Geometry t.model t.frame t.order t.twist.phase P) :
    FineExterior.Model Y t.family ∧ FineExterior.Model Z t.family := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact t.twist.models t.hc (FineMatrix.Native.compactData t.model.compact t.reg) d

end Setup

end BMSZ.Theory.FinePure
