import CombUnipotent.Cartans.RealParameterSignedCoset
import CombUnipotent.Cartans.RealMatrixPacketGeneratorCount

/-! # Undoing the choice of paired bad coordinates and its orientation -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Diagonal Continuation
variable {c : Component} {P : YoungDiagram}

def undo (hp : Ranked c (P,P)) (u : Bool) : SignedPerm (Letters P.card) ≃* SignedPerm c.I :=
  (MulAut.conj (toggleSign P.card u)).symm.trans (signedCongr (doubled hp)).symm

theorem undo_half (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool)
    (g : factorGroup c) : undo hp u (halfEquiv hp hf u g).val = g.val := by
  let z := MulAut.conj (toggleSign P.card u)
  let e := signedCongr (doubled hp)
  change e.symm (z.symm (z (e g.val))) = g.val
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem undo_parity (hp : Ranked c (P,P)) (u : Bool) (g : SignedPerm (Letters P.card)) :
    parity (undo hp u g) = parity g := by
  let z := toggleSign P.card u
  obtain ⟨w,rfl⟩ := (MulAut.conj z).surjective g
  change parity (rename (doubled hp).symm ((MulAut.conj z).symm (MulAut.conj z w))) =
    parity (z*w*z⁻¹)
  rw [MulEquiv.symm_apply_apply, parity_rename, map_mul, map_mul, mul_comm (parity z),
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

def undoPair (hp : Ranked c (P,P)) (u : Bool) (J : Type) :
    Cross (Letters P.card) J ≃* Cross c.I J :=
  (undo hp u).prodCongr (MulEquiv.refl _)

variable {J : Type} [Fintype J]

theorem undo_joint (hp : Ranked c (P,P)) (u : Bool) (x : Cross (Letters P.card) J) :
    undoPair hp u J x ∈ Wreath.joint c.I J ↔ x ∈ Wreath.joint (Letters P.card) J := by
  rw [joint_iff, joint_iff]
  exact iff_of_eq (congrArg (· = parity x.2) (undo_parity hp u x.1))

theorem undo_range (hp : Ranked c (P,P)) (u : Bool) (x : Cross c.I J) :
    (∃ v : Wreath.joint (Letters P.card) J, undoPair hp u J v.val = x) ↔
      x ∈ Wreath.joint c.I J := by
  obtain ⟨y,rfl⟩ := (undoPair hp u J).surjective x
  rw [undo_joint]
  exact ⟨fun ⟨v,hv⟩ ↦ ((undoPair hp u J).injective hv : v.val = y) ▸ v.property,
    fun hy ↦ ⟨⟨y,hy⟩,rfl⟩⟩

end BMSZ.Counting.RealTorus.Coherent.Signed
