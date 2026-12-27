import CombUnipotent.Cartans.RealMatrixPacketEvaluation

/-! # A single-weight criterion on coherent functions for the packet count -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Y : System (Signed.Lattice P) V} (D : Y.Invariant (Signed.matrix P))

include D in
theorem integral_invariant : Y.Invariant (Signed.integral P.coordinates.ambient) where
  block g ν := by
    rw [← Signed.matrix_integral P]
    exact D.block _ _
  weights g f := by
    have he : (Signed.integral P.coordinates.ambient).linear g =
        (Signed.matrix P).linear (P.matrixTable.incl g) := by
      exact AddMonoidHom.ext fun ν ↦ (Signed.integral_linear (Signed.coordinates P) g ν).symm
    rw [he, D.weights]

theorem restriction_on_functions :
    (continuation D).comp P.matrixTable.incl = continuation (integral_invariant D) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  funext ν
  change F.val ((Signed.matrix P).act (P.matrixTable.incl g)⁻¹ ν) =
    F.val ((Signed.integral P.coordinates.ambient).act g⁻¹ ν)
  rw [← map_inv, Signed.matrix_integral]

variable (e : (realize P.whole).Equiv (continuation (integral_invariant D)))
  (b : Basis P.matrixTable.Space ℂ Y.space) (r : P.matrixTable.C → ℕ) (ν : Signed.Lattice P)

include e

theorem standard_at_weight (hi : Function.Injective (Y.evaluation ν))
    {S : Set P.matrixTable.ambient} (hS : Subgroup.closure S = ⊤)
    (ht : ∀ g ∈ S, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    P.matrixCartans.Standard := by
  have he : (realize P.whole).Equiv ((continuation D).comp P.matrixTable.incl) :=
    (restriction_on_functions D).symm ▸ e
  exact P.matrixTable.standard_of_decomposition (realize P.whole) (continuation D) he
    (P.matrixTable.decomposition_at_weight D b r ν hi hS ht)

theorem reduce_at_weight (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (hi : Function.Injective (Y.evaluation ν))
    {S : Set P.matrixTable.ambient} (hS : Subgroup.closure S = ⊤)
    (hs : ∀ g ∈ S, P.matrixTable.AtWeight b r ν (Signed.matrix P) g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (standard_at_weight D e b r ν hi hS hs)

end BMSZ.Theory.Packet
