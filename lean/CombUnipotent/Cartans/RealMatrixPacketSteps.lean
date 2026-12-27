import CombUnipotent.Cartans.RealMatrixPacketFunctions
import CombUnipotent.Cartans.RealParameterSteps

/-! # The coherent continuation comparison on explicit signed generators -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

def steps := Signed.steps (Signed.coordinates P)

theorem steps_generate : Subgroup.closure P.steps = ⊤ :=
  Signed.steps_generate (Signed.coordinates P)

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Y : System (Signed.Lattice P) V} (D : Y.Invariant (Signed.matrix P))
  (e : (realize P.whole).Equiv (continuation (integral_invariant D)))
  (b : Basis P.matrixTable.Space ℂ Y.space) (r : P.matrixTable.C → ℕ) (ν : Signed.Lattice P)

theorem full_on_steps (hi : Function.Injective (Y.evaluation ν))
    (hs : ∀ g ∈ P.steps, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    P.matrixTable.InducedDecomposition (continuation D) :=
  P.matrixTable.decomposition_at_weight D b r ν hi P.steps_generate hs

include e

theorem standard_on_steps (hi : Function.Injective (Y.evaluation ν))
    (hs : ∀ g ∈ P.steps, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    P.matrixCartans.Standard :=
  standard_at_weight D e b r ν hi P.steps_generate hs

theorem reduce_on_steps (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (hi : Function.Injective (Y.evaluation ν))
    (hs : ∀ g ∈ P.steps, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_at_weight D e b r ν ht hf ho hv hg hi P.steps_generate hs

end BMSZ.Theory.Packet
