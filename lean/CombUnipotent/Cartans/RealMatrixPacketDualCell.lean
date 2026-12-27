import CombUnipotent.Cartans.RealMatrixPacketRows

/-! # The dual occurrence bound from the same highest weight comparison -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Continuation Counting.JInduction Module Representation
open Counting.Continuation.Wall (Slice Grouped)
variable (P : Packet)

/-- Weak duality as in Counting Definition 4.20. Keep the realization of
the dual cell inside a second continuation problem, so the bound for
its constituents is a consequence of the same argument as (4.17). -/
structure DualCell (z : P.C) where
  whole : FDRep ℂ P.G
  I : Type
  b : Basis I ℂ whole.V
  highest : P.Highest whole b
  X : FDRep ℂ P.G
  n : P.L
  data : P.CellData X n
  slice : Slice P.simple (realize whole) (realize X) b data.realGraph.b
  attached : highest.label (slice.embedding slice.origin) = n
  sign : (realize X).Equiv (Wreath.twist P.ε (realize (P.cells z)))

namespace DualCell
variable {P} {z : P.C} (D : P.DualCell z)

theorem associated : P.Associated D.X D.n :=
  D.highest.associated D.slice D.attached D.data

theorem bound (l : P.L) (h : P.res.mult (realize D.X) l ≠ 0) :
    P.family D.n ≤ P.family l := D.associated.2.1 l h

end DualCell

theorem weak_of_cells (D : P.Rows) (E : ∀ z, P.DualCell z) : P.WeakDuals :=
  fun z ↦ ⟨D.associated z, (E z).X, (E z).n, (E z).associated, ⟨(E z).sign⟩⟩

end BMSZ.Theory.Packet
