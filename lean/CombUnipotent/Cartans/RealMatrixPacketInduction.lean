import CombUnipotent.Cartans.RealMatrixPacketRestriction

/-! # Counting from Theorem 4.5 for the full cross group -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction

theorem matrix_standard_iff_induced :
    P.matrixCartans.Standard ↔ P.matrixTable.IntegralModule (realize P.whole) :=
  P.matrixTable.standard_iff_integral_module _

theorem matrix_standard_iff_basis : P.matrixCartans.Standard ↔ P.MatrixBasis :=
  P.matrixTable.standard_iff_monomial_basis _

theorem matrix_standard_iff_extension :
    P.matrixCartans.Standard ↔ P.matrixTable.FullModule (realize P.whole) :=
  P.matrixTable.standard_iff_full_module _

variable {P} {U : Type} [AddCommGroup U] [Module ℂ U]
  (σ : Representation ℂ P.matrixTable.ambient U)
  (e : (realize P.whole).Equiv (σ.comp P.matrixTable.incl))

include e in
theorem matrix_basis_of_induction (h : P.matrixTable.InducedDecomposition σ) :
    P.MatrixBasis :=
  P.matrixTable.basis_of_decomposition (realize P.whole) σ e h

include e in
theorem reduce_with_induction (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hg : P.GeometricCut) (hs : P.matrixTable.InducedDecomposition σ) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_basis ht hf ho hv hg (matrix_basis_of_induction σ e hs)

end BMSZ.Theory.Packet
