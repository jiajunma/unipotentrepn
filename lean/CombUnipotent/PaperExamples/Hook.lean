import CombUnipotent.PaperExamples.Rows
import CombUnipotent.MYD.Prop11_5_AtomicDischarge

/-! # The three-cell hook and the signed bipartition in JAMS Examples 3.2 and 3.4 -/

namespace BMSZ.PaperExamples
open PaintedYoungDiagram DRCSymbol

abbrev Triple := DRCSymbol × DRCSymbol × DRCSymbol

/-- The entries are the corner, the cell to its right and the cell below it. -/
def hook (t : Triple) : PaintedYoungDiagram :=
  draw [[t.1,t.2.1],[t.2.2]] (show [2,1].SortedGE by decide)

def hookShape := YoungDiagram.ofRowLens [2,1] (by decide)

def hookRule (t : Triple) : Prop :=
  match t.1 with
  | .dot => True
  | .s => t.2.1 ∈ ({r,c,d} : Finset DRCSymbol) ∧ t.2.2 ∈ ({s,r,c,d} : Finset DRCSymbol)
  | .r => t.2.1 ∈ ({c,d} : Finset DRCSymbol) ∧ t.2.2 ∈ ({r,c,d} : Finset DRCSymbol)
  | .c => t.2.1 ∈ ({c,d} : Finset DRCSymbol) ∧ t.2.2 = d
  | .d => False

set_option synthInstance.maxSize 1024 in
instance (t : Triple) : Decidable (hookRule t) := by
  unfold hookRule
  split <;> infer_instance

theorem hook_valid (t : Triple) : (hook t).PaperValid ↔ hookRule t := by
  rw [← checks_iff]
  exact (show ∀ u : Triple, Checks (hook u) ↔ hookRule u by decide +kernel) t

def entries (D : PaintedYoungDiagram) : Triple :=
  (D.paint 0 0,D.paint 0 1,D.paint 1 0)

theorem entries_hook (t : Triple) : entries (hook t) = t := rfl

theorem hook_entries (D : PaintedYoungDiagram) (hs : D.shape = hookShape) :
    hook (entries D) = D := by
  symm
  apply (onShape_eq_iff D hookShape (read [[D.paint 0 0,D.paint 0 1],[D.paint 1 0]])).mpr
  refine ⟨hs,?_⟩
  intro i j hij
  rw [hs] at hij
  have hc : ∀ q ∈ hookShape.cells, q = (0,0) ∨ q = (0,1) ∨ q = (1,0) := by decide
  rcases hc _ hij with he|he|he <;> cases he <;> rfl

abbrev Hooks := {D : PaintedYoungDiagram // D.shape = hookShape ∧ D.PaperValid}

def hookEquiv : Hooks ≃ {t : Triple // hookRule t} where
  toFun D := ⟨entries D.val,(hook_valid _).mp (by rw [hook_entries _ D.prop.1]; exact D.prop.2)⟩
  invFun t := ⟨hook t.val,rfl,(hook_valid _).mpr t.prop⟩
  left_inv D := Subtype.ext (hook_entries _ D.prop.1)
  right_inv t := Subtype.ext (entries_hook t.val)

def cornerCount (x : DRCSymbol) : ℕ :=
  (Finset.univ.filter (fun t : Triple ↦ hookRule t ∧ t.1 = x)).card

theorem jams_3_2 :
    [cornerCount dot,cornerCount s,cornerCount r,cornerCount c,cornerCount d] =
      [25,12,6,2,0] ∧ Nat.card Hooks = 45 := by
  constructor
  · decide +kernel
  · rw [Nat.card_congr hookEquiv,Nat.card_eq_fintype_card]
    decide +kernel

/-- The rows of Example 3.4, without omitting any repeated letters. -/
def signedExample : PBP :=
  PBP.ofLegal .Bplus (draw [[dot,c],[dot],[c]]) (draw [[dot,s,r],[dot],[r],[r]])
    (by decide +kernel)

theorem jams_3_4 :
    signedExample.γ = .Bplus ∧ signedExample.cardCells = 10 ∧
      signedExample.signature = (13,8) ∧
      signedExample.signature.1 + signedExample.signature.2 = 21 ∧ signedExample.epsilon = 1 := by
  decide +kernel

end BMSZ.PaperExamples
