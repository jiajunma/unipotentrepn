import CombUnipotent.Cartans.RealMatrixPacketBasis

/-! # The packet count from the cross action on a standard basis -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction

/-- A realization of the standard-module theorem by a basis indexed by
the actual Cartan parameters of the given classical space. -/
def MatrixBasis : Prop := P.matrixTable.MonomialBasis (realize P.whole)

theorem standard_of_matrix_basis (h : P.MatrixBasis) : P.matrixCartans.Standard :=
  P.matrixTable.standard_of_basis (realize P.whole) h

variable {P}

theorem reduce_with_basis (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hg : P.GeometricCut) (hb : P.MatrixBasis) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (P.standard_of_matrix_basis hb)

end BMSZ.Theory.Packet
