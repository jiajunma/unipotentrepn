import CombUnipotent.Specht.PathAssembly

/-! # The block types for all six pairs of coherent continuation formulas -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri
open Analysis (Kind)

variable {P Q : YoungDiagram} {C R : Layout} {f g : DRCSymbol → Prop}

/-- Only the two conditions on allowed letters change. -/
def convertTables (h : ∀ i, symbols C R false i ↔ f i) (j : ∀ i, symbols C R true i ↔ g i)
    (P Q : YoungDiagram) : Tables C R P Q ≃ Path P Q f g where
  toFun t := ⟨t.left,t.right,t.base,by
    rw [← show symbols C R false = f by exact funext fun i ↦ propext (h i)]
    exact t.leftOK,by
    rw [← show symbols C R true = g by exact funext fun i ↦ propext (j i)]
    exact t.rightOK⟩
  invFun t := ⟨t.left,t.right,t.base,by
    rw [show symbols C R false = f by exact funext fun i ↦ propext (h i)]
    exact t.leftOK,by
    rw [show symbols C R true = g by exact funext fun i ↦ propext (j i)]
    exact t.rightOK⟩
  left_inv _ := rfl
  right_inv _ := rfl

def columns : RootType → Layout
  | .Bplus | .Bminus => .same true
  | .C => .across true
  | .D => .same false
  | .M => .across false

def rows : RootType → Layout
  | .Bplus | .Bminus | .M => .across false
  | .C | .D => .same false

def badRows : Kind → Layout
  | .B | .M => .same false
  | .C | .D => .across true
  | .Cstar | .Dstar => .absent

def ordinaryTables (γ : RootType) (P Q : YoungDiagram) :
    Tables (columns γ) (rows γ) P Q ≃ Ordinary γ P Q :=
  convertTables (by intro i; cases γ <;> cases i <;>
      simp [symbols,columns,rows,Layout.allows,DRCSymbol.allowed])
    (by intro i; cases γ <;> cases i <;>
      simp [symbols,columns,rows,Layout.allows,DRCSymbol.allowed]) _ _

def badTables (s : Kind) (P : YoungDiagram) :
    Tables .absent (badRows s) (Bad.half P true) (Bad.half P false) ≃ BadPath P s :=
  convertTables (by intro i; cases s <;> cases i <;>
      simp [symbols,badRows,Layout.allows,onlyCD,
        Bad.odd,Bad.free,Orbit.quaternionic,root,DualPart.oddRows])
    (by intro i; cases s <;> cases i <;>
      simp [symbols,badRows,Layout.allows,onlyCD,
        Bad.odd,Bad.free,Bad.rightC,Orbit.quaternionic,root,DualPart.oddRows]) _ _

def symplecticTables (P Q : YoungDiagram) :
    Tables (.same true) .absent P Q ≃ CPath P Q :=
  convertTables (by intro i; cases i <;>
      simp [symbols,Layout.allows,onlySR]) (by intro i; cases i <;>
      simp [symbols,Layout.allows,onlySR]) _ _

def orthogonalTables (P Q : YoungDiagram) :
    Tables (.across false) .absent P Q ≃ DPath P Q :=
  convertTables (by intro i; cases i <;>
      simp [symbols,Layout.allows,onlySR]) (by intro i; cases i <;>
      simp [symbols,Layout.allows,onlySR]) _ _

theorem inducing_rank (k : Sizes C R) :
    (inducing C R k).rank = 2*k.1 + C.amount k.2.1 + R.amount k.2.2 := by
  simp only [inducing,Layout.rank_attach,rank_paired,two_mul]

theorem sizes_rank (w : Tables C R P Q) :
    (inducing C R (sizes w)).rank = P.card + Q.card := by
  rw [inducing_rank]
  change 2*w.left.dot.card + C.amount (colsOf w).size + R.amount (rowsOf w).size = _
  rw [Stage.profile,Stage.profile]
  change 2*w.left.dot.card + (w.amount .s + w.amount .r) + (w.amount .c + w.amount .d) = _
  rw [← add_assoc,← add_assoc,w.total]

theorem indices_rank (x : Indices C R P Q) :
    (inducing C R x.1).rank = P.card + Q.card := by
  rw [← terms_sizes x,sizes_rank]

end BMSZ.Counting.Wreath
