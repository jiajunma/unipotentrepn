import CombUnipotent.Cartans.EvenWeyl
import CombUnipotent.Specht.CartanCoordinatesAction

/-! # The two compact signatures and the action of the real normalizer -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Sum
variable {T A B G : Type} {t s r : ℕ}

@[ext] structure Packet (s r : ℕ) (e : B ⊕ G ≃ Space T A (s+r)) where
  raw : ParameterFrame false e

variable {e : B ⊕ G ≃ Space T A (s+r)}

namespace Packet

abbrev chart (v : Packet s r e) := v.raw.chart
abbrev data (v : Packet s r e) := v.raw.data

def changeBy (w : Normal T A s r) (v : Packet s r e) : Packet s r e :=
  ⟨incl w * v.chart,w • v.data,fun i ↦ (preserves w v.data _).trans (v.raw.compatible i)⟩

instance : MulAction (Normal T A s r) (Packet s r e) where
  smul := changeBy
  one_smul v := Packet.ext (ParameterFrame.ext
    (by change incl 1 * v.chart = _; rw [map_one,one_mul]) (one_smul _ v.data))
  mul_smul w z v := Packet.ext (ParameterFrame.ext
    (by change incl (w*z) * v.chart = _; rw [map_mul,mul_assoc]; rfl)
    (mul_smul _ _ v.data))

instance : MulAction (Cross B G) (Packet s r e) where
  smul u v := ⟨u • v.raw⟩
  one_smul v := Packet.ext (one_smul (Cross B G) v.raw)
  mul_smul u w v := Packet.ext (mul_smul u w v.raw)

theorem commuting (u : Cross B G) (w : Normal T A s r) (v : Packet s r e) :
    u • (w • v) = w • (u • v) := Packet.ext (ParameterFrame.ext (mul_assoc _ _ _) rfl)

theorem fiber (v z : Packet s r e) :
    (∃ u : Cross B G, u • v = z) ↔ v.data = z.data :=
  (exists_congr fun _ ↦ Packet.ext_iff).trans (ParameterFrame.fiber v.raw z.raw)

theorem actual_change (v : Packet s r e) (w : Normal T A s r) (i : A) :
    (w • v).raw.actual (w.1.1.2.π i) = v.raw.actual i := by
  have ho : (w • v).raw.orientation (w.1.1.2.π i) =
      v.raw.orientation i * w.1.1.2.ε i := by
    change ((incl w * v.chart)⁻¹).ε ((incl w).π (Frame.axis i)) = _
    rw [mul_inv_rev,mul_sign,inv_sign,inv_perm]
    simp
    rfl
  change SplitSlot.turn _ ((w • v.data).split _) = _
  rw [ho,Assignment.split_image,← SplitSlot.turn_mul (show
      (v.raw.orientation i*w.1.1.2.ε i)*(v.raw.orientation i*w.1.1.2.ε i) = 1 by
        rw [mul_mul_mul_comm,w.1.1.2.sq,mul_one]; exact (v.chart⁻¹).sq _) (w.1.1.2.sq _),
      mul_assoc,w.1.1.2.sq,mul_one]
  rfl

theorem character_change [Fintype A] (v : Packet s r e) (w : Normal T A s r) :
    Split.character (w • v).raw.actual = cross w.1.1.2 (Split.character v.raw.actual) := by
  apply MonoidHom.ext
  intro a
  rw [Split.character_apply,← Equiv.prod_comp w.1.1.2.π]
  simp only [actual_change]
  rfl

theorem orientation_change [Fintype T] [Fintype A] (v : Packet s r e) (w : Normal T A s r) :
    orientation (w • v).raw = orientation v.raw ↔ w ∈ proper _ _ _ _ := by
  change parity (incl w * v.chart) = parity v.chart ↔ parity (incl w) = 1
  rw [map_mul,← mul_left_inj' (show parity v.chart ≠ 0 from
    IsUnit.ne_zero ((Group.isUnit v.chart).map parity)) (b := (1:ℂ)),one_mul]

end Packet

open TypeD.Lines

variable [Fintype A]

def realProper : proper (Fin t) A s r ≃* realWeyl t s r A where
  toFun w := ⟨toMatrix w.val,(proper_iff _).mp w.property⟩
  invFun w := ⟨toMatrix.symm w.val,(proper_iff _).mpr
    (by rw [MulEquiv.apply_symm_apply]; exact w.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [DecidableEq A]

def matrixProper :
    (matrixGroup t s r A ⧸ (projection t s r A).ker) ≃* proper (Fin t) A s r :=
  (quotientEquiv _ _ _ _).trans realProper.symm

theorem on_signs {f : B ⊕ G ≃ Space (Fin t) A (s+r)} (v : Packet s r f)
    (a : matrixGroup t s r A) {x y : A → ℤˣ}
    (h : a.val.inv * Matrix.diagonal (splitSigns t s r x) * a.val.val =
      Matrix.diagonal (splitSigns t s r y)) :
    Split.character ((realProper.symm (projection t s r A a)).val • v).raw.actual x =
      Split.character v.raw.actual y := by
  rw [Packet.character_change]
  exact conjugate_character a _ h

end BMSZ.Counting.CartanD
