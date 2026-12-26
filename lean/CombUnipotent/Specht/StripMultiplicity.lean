import CombUnipotent.Specht.RowTransport
import CombUnipotent.CountingProof.PieriBranching

/-! # Actual Hom dimensions on every edge in (8.16) -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

/-- Take the first block of letters. The restriction theorems prove
the same values for every embedding of this block. -/
def rowDim (P Q : YoungDiagram) : ℕ :=
  if h : P.card ≤ Q.card then Module.finrank ℂ
    (rowSpace (Fin.castLEEmb h) (spechtRep (canonicalTableau P rfl))
      (spechtRep (canonicalTableau Q rfl)))
  else 0

def colDim (P Q : YoungDiagram) : ℕ :=
  if h : P.card ≤ Q.card then Module.finrank ℂ
    (columnSpace (Fin.castLEEmb h) (spechtRep (canonicalTableau P rfl))
      (spechtRep (canonicalTableau Q rfl)))
  else 0

theorem row_dim (P Q : YoungDiagram) : rowDim P Q = if Horizontal P Q then 1 else 0 := by
  unfold rowDim
  split
  · exact row_pieri _ _ _
  · next h => exact (ite_eq_right (mt card_mono h)).symm

theorem column_dim (P Q : YoungDiagram) : colDim P Q = if Vertical P Q then 1 else 0 := by
  unfold colDim
  split
  · exact column_pieri _ _ _
  · next h =>
    apply Eq.symm
    apply ite_eq_right
    intro hv
    exact h (by simpa using card_mono (horizontal_cells.mpr (vertical_cells.mp hv)))

/-- Arbitrary intermediate diagrams. There are no containment conditions
or strip conditions in this type. -/
structure Terms where
  dot : YoungDiagram
  s : YoungDiagram
  r : YoungDiagram
  c : YoungDiagram

namespace Terms

def weight (T : Terms) (P : YoungDiagram) :=
  colDim T.dot T.s * colDim T.s T.r * rowDim T.r T.c * rowDim T.c P

theorem positive (T : Terms) : 0 < T.weight P ↔
    ((Vertical T.dot T.s ∧ Vertical T.s T.r) ∧ Horizontal T.r T.c) ∧ Horizontal T.c P := by
  simp only [weight,row_dim,column_dim]
  split_ifs <;> simp_all

def fromChain (t : Chain P) : Terms := ⟨t.dot,t.s,t.r,t.c⟩

theorem weight_one (t : Chain P) : (fromChain t).weight P = 1 := by
  simp [weight,row_dim,column_dim,fromChain,t.addS,t.addR,t.addC,t.addD]

end Terms

/-- Count each tuple with its product of actual branching multiplicities. -/
abbrev Series (P : YoungDiagram) := Σ T : Terms, Fin (T.weight P)

def series (P : YoungDiagram) : Series P ≃ Chain P where
  toFun x :=
    let h := x.1.positive.mp (Nat.zero_lt_of_lt x.2.isLt)
    ⟨x.1.dot,x.1.s,x.1.r,x.1.c,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  invFun t := ⟨Terms.fromChain t,⟨0,by rw [Terms.weight_one t]; decide⟩⟩
  left_inv := by
    rintro ⟨T,e⟩
    have h := T.positive.mp (Nat.zero_lt_of_lt e.isLt)
    let t : Chain P := ⟨T.dot,T.s,T.r,T.c,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
    have he : T.weight P = 1 := Terms.weight_one t
    have hl := e.isLt
    have hz : 0 = e.val := by omega
    exact congrArg (Sigma.mk T) (Fin.ext hz)
  right_inv _ := rfl

end BMSZ.Counting.Pieri
