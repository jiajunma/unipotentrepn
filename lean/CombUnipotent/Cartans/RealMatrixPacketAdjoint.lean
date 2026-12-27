import CombUnipotent.Cartans.RealParameterRootRestriction
import CombUnipotent.Cartans.RealMatrixPacketSteps

/-! # The adjoint restriction in the standard character identity -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

abbrev adjointLattice := Signed.Adjoint P.xs P.s

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Y : System (Signed.Lattice P) V} {Z : System P.adjointLattice V}
  {a : Signed.Lattice P} (D : Y.Invariant (Signed.matrix P))
  (H : Y.Inclusion Z a (Signed.rootInclusion P.s _))

def adjointAction :=
  continuation (Signed.sub_invariant (Signed.coordinates P) D H)

variable (e : (realize P.whole).Equiv (adjointAction D H))
  (hY : ∀ ν, Signed.IsRegular ν → Function.Bijective (Y.evaluation ν))
  (hZ : ∀ μ, Signed.IsRegular (a+μ.val) → Function.Bijective (Z.evaluation μ))
  (b : Basis P.matrixTable.Space ℂ Y.space) (r : P.matrixTable.C → ℕ) (ν : Signed.Lattice P)

include e hY hZ

theorem standard_on_adjoint (hν : Signed.IsRegular ν)
    (hs : ∀ g ∈ P.steps, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    P.matrixCartans.Standard := by
  obtain ⟨u,_⟩ := Signed.restriction_to_adjoint (Signed.coordinates P) D H hY hZ
  exact P.matrixTable.standard_of_decomposition (realize P.whole) (continuation D)
    (e.trans u.symm) (full_on_steps D b r ν (hY _ hν).1 hs)

theorem reduce_on_adjoint (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (hν : Signed.IsRegular ν)
    (hs : ∀ g ∈ P.steps, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (standard_on_adjoint D H e hY hZ b r ν hν hs)

end BMSZ.Theory.Packet
