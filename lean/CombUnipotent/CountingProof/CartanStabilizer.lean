import CombUnipotent.CountingProof.CartanSigns

/-! # Actual signed stabilizers of the doubled infinitesimal character -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

def stabilizer (x : I → ℤ) : Subgroup (SignedPerm I) where
  carrier := {g | Fixes x g}
  one_mem' := by intro i; simp
  mul_mem' {g h} hg hh := by
    intro i
    rw [mul_perm,Perm.mul_apply,hg,hh,mul_sign,mul_assoc]
  inv_mem' {g} h := by
    intro i
    have he := h (g.π⁻¹ i)
    rw [show g.π (g.π⁻¹ i) = i from g.π.apply_symm_apply i] at he
    rw [inv_perm,inv_sign,he,← mul_assoc,g.sq,one_mul]

theorem signOf_inv (x : I → ℤ) : (signOf x)⁻¹ = signOf x := by
  exact SignedPerm.ext rfl rfl

theorem signOf_sq (x : I → ℤ) : signOf x * signOf x = 1 :=
  (congrArg (· * signOf x) (signOf_inv x).symm).trans (inv_mul_cancel _)

variable {x : I → ℤ}

theorem conjugate_mem (hx : ∀ i, x i ≠ 0) (p : Perm I)
    (h : ∀ i, (x (p i)).natAbs = (x i).natAbs) :
    signOf x * permute p * (signOf x)⁻¹ ∈ stabilizer x :=
  (fixes_iff hx _).mpr (by simpa [signOf] using h)

variable [Fintype I]

theorem stabilizer_even (hx : ∀ i, x i ≠ 0) : stabilizer x ≤ even I := by
  intro g hg
  rw [mem_even,((fixes_iff hx g).mp hg).2,map_mul,map_mul,signOf_inv,
    parity_permute,mul_one,parity_sq]

def toEven (hx : ∀ i, x i ≠ 0) : stabilizer x →* even I :=
  Subgroup.inclusion (stabilizer_even hx)

end BMSZ.Counting.Paired
