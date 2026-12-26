import CombUnipotent.CountingProof.CartanSigns

/-! # The two paired Cartans differ by a change of one sign in each pair -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

/-- The torus coordinate change from real differences to imaginary
differences. It need not lie in the type D Weyl group. -/
def alternate (I : Type) : SignedPerm (Doubled I) :=
  ⟨1,fun i ↦ if i.2 then -1 else 1,fun _ ↦ by split <;> simp⟩

theorem alternate_inv (I : Type) : (alternate I)⁻¹ = alternate I := by
  exact SignedPerm.ext rfl rfl

theorem alternate_sq (I : Type) : alternate I * alternate I = 1 := by
  simpa only [alternate_inv] using inv_mul_cancel (alternate I)

theorem other_bit (g : H I) (i : I) : (g.val.π (i,true)).2 = !(g.val.π (i,false)).2 := by
  obtain ⟨p,h⟩ := (mem_H.mp g.prop).1
  have hn : (g.val.π (i,true)).2 ≠ (g.val.π (i,false)).2 := by
    intro he
    have hi := g.val.π.injective (Prod.ext ((h (i,true)).trans (h (i,false)).symm) he)
    cases hi
  exact Bool.eq_not_of_ne hn

/-- This conjugation preserves H setwise. It exchanges the roles
of ordinary and negative interchange. -/
theorem alternate_mem (g : H I) : alternate I * g.val * (alternate I)⁻¹ ∈ H I := by
  rw [alternate_inv]
  refine ⟨(mem_H.mp g.prop).1,?_⟩
  rintro ⟨i,_|_⟩
  · rfl
  · have h := (mem_H.mp g.prop).2 (i,true)
    simp only [mul_sign,alternate,Perm.one_apply,other_bit,h]
    cases (g.val.π (i,false)).2 <;> simp

def reorder (I : Type) : H I ≃* H I where
  toFun g := ⟨_,alternate_mem g⟩
  invFun g := ⟨_,alternate_mem g⟩
  left_inv g := by
    apply Subtype.ext
    change alternate I * (alternate I * g.val * (alternate I)⁻¹) * (alternate I)⁻¹ = g.val
    rw [alternate_inv,← mul_assoc,← mul_assoc,alternate_sq,one_mul,mul_assoc,alternate_sq,mul_one]
  right_inv g := by
    apply Subtype.ext
    change alternate I * (alternate I * g.val * (alternate I)⁻¹) * (alternate I)⁻¹ = g.val
    rw [alternate_inv,← mul_assoc,← mul_assoc,alternate_sq,one_mul,mul_assoc,alternate_sq,mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change alternate I * (g.val * h.val) * (alternate I)⁻¹ =
      (alternate I * g.val * (alternate I)⁻¹) * (alternate I * h.val * (alternate I)⁻¹)
    group

variable [Fintype I]

theorem alternate_parity (I : Type) [Fintype I] :
    parity (alternate I) = (-1:ℂ)^(Fintype.card I) := by
  simp [parity_apply,alternate,Fintype.prod_prod_type]

def etaStar : H I →* ℂ := eta.comp (reorder I).toMonoidHom

theorem etaStar_apply (g : H I) :
    etaStar g = ∏ i, ((if (g.val.π (i,false)).2 then -1 else 1) * g.val.ε (i,false)) := by
  change (∏ i, (alternate I * g.val * (alternate I)⁻¹).ε (i,false)) = _
  simp [alternate]

theorem orientation_factor (x : Doubled I → ℤ) :
    (branch (2 * Fintype.card I) (negatives x)).eigen =
      parity (alternate I) * parity (signOf x) := by
  rw [branch_sign,Nat.mul_div_cancel_left _ (by decide : 0 < 2),alternate_parity,sign_parity]

end BMSZ.Counting.Paired
