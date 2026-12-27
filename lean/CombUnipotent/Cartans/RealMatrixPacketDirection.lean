import CombUnipotent.Cartans.RealMatrixPacketRescale

/-! # The simple-reflection criterion using actual imaginary root directions -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module CartanSp

variable {b c : ℕ} (e : Fin b ≃ AxisB P.xs P.s) (f : Fin c ≃ AxisG P.xs P.s)

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ P.G V} (u : (realize P.whole).Equiv ρ)
  (r : P.matrixTable.C → ℕ)

include u in
theorem standard_iff_directions :
    P.matrixCartans.Standard ↔ ∃ B : Basis P.matrixTable.Space ℂ V,
      ∀ g ∈ P.simpleRoots e f, P.matrixTable.DirectionStep P.chambers ρ B r g := by
  rw [standard_iff_simple e f u r]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨P.matrixTable.rescale P.chambers B, fun g hg ↦
      P.matrixTable.denormalize P.chambers ρ B r (hB g hg)⟩
  · rintro ⟨B,hB⟩
    exact ⟨P.matrixTable.rescale P.chambers B, fun g hg ↦
      P.matrixTable.normalize P.chambers ρ B r (hB g hg)⟩

variable {Z : System P.adjointLattice V} {a : Signed.Lattice P}
  (D : Z.Invariant (Signed.rootAction (Signed.coordinates P) a))
  (v : (realize P.whole).Equiv (continuation D))
  (ν : P.adjointLattice) (hν : Function.Bijective (Z.evaluation ν))

include v in
theorem reduce_on_directions (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (B : Basis P.matrixTable.Space ℂ (Z.block ν))
    (hs : ∀ g ∈ P.simpleRoots e f,
      P.matrixTable.DirectionStep P.chambers (atBlock D ν hν) B r g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg
    ((standard_iff_directions e f (v.trans (evaluationEquiv D ν hν)) r).mpr ⟨B,hs⟩)

end BMSZ.Theory.Packet
