import CombUnipotent.Cartans.RealMatrixPacketDirectionTrace

/-! # Direct tests for the full and the restricted signed fixed point formulas -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

theorem standard_iff_signed_fixed :
    P.matrixCartans.Standard ↔ ∀ g, (realize P.whole).character g =
      P.matrixTable.signedFixed P.chambers (P.matrixTable.incl g) :=
  P.matrixTable.standard_iff_fixed _ _

theorem reduce_on_fixed (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (hs : ∀ g, (realize P.whole).character g =
      P.matrixTable.signedFixed P.chambers (P.matrixTable.incl g)) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (P.standard_iff_signed_fixed.mpr hs)

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Y : System (Signed.Lattice P) V} (D : Y.Invariant (Signed.matrix P))
  (b : Basis P.matrixTable.Space ℂ Y.space) (r : P.matrixTable.C → ℕ) (ν : Signed.Lattice P)

theorem full_on_directions (hi : Function.Injective (Y.evaluation ν))
    (hs : ∀ g ∈ P.steps, P.matrixTable.CompareAt P.chambers b r ν (Signed.matrix P) g) :
    P.matrixTable.InducedDecomposition (continuation D) :=
  P.matrixTable.decomposition_from_directions P.chambers D b r ν hi P.steps_generate hs

end BMSZ.Theory.Packet
