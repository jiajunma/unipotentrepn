import CombUnipotent.Cartans.RealMatrixPacket

/-! # Counting from the matrix version of Theorem 4.5, without a chart-matching input -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

theorem matrix_irrelevant (T : OrbitTable P.G) :
    ({ P with table := T } : Packet).matrixTable = P.matrixTable := rfl

theorem matrix_idempotent : P.matrixCartans.matrixCartans = P.matrixCartans := rfl

theorem matrix_independent (T : OrbitTable P.G) :
    ({ P with table := T } : Packet).matrixCartans.Standard ↔ P.matrixCartans.Standard :=
  Iff.rfl

variable {P}

/-- The five inputs about cells and evaluation, and the standard module theorem
on the matrix Cartans. No input on a list of signed frames is needed. -/
theorem reduce_with_matrices (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hg : P.GeometricCut) (hs : P.matrixCartans.Standard) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_cartans ht hf ho hv hg (P.matrix_standard_iff.mp hs)

end BMSZ.Theory.Packet
