import CombUnipotent.Cartans.RealMatrixAdapt
import CombUnipotent.Cartans.RealMatrixParity

/-! # Recovering the paired form directly from orthogonal eigenlines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

def coeff (i : R.Weight) := C.B (R.weights i) (R.weights (R.partner i))

theorem weights_B (i k : R.Weight) :
    C.B (R.weights i) (R.weights k) = if R.partner i = k then R.coeff i else 0 := by
  split
  · next he => rw [← he]; rfl
  · next hn =>
      exact R.unpaired (R.weights_eigen i) (R.weights_eigen k)
        (fun h ↦ hn (Subtype.ext h))

variable (he : C.ε = 1) (hd : C.d = 1)

include he hd in
theorem K_sign (i : R.Weight) :
    ∃ c : ℂ, K C (R.weights i) = c • R.weights (R.partner i) ∧ c*c = 1 := by
  rcases lt_trichotomy i.val.re 0 with h|h|h
  · exact ⟨1,by rw [R.K_negative i h,he],one_mul _⟩
  · obtain ⟨c,hc,hs⟩ := R.L_compact i h
    refine ⟨conj c,?_,?_⟩
    · rw [K,hc,map_smulₛₗ C.J,R.J_weights (by rw [he,hd,one_mul]),
        (R.compact_weight i).mpr h]
    · rw [← map_mul,hs,hd,map_one]
  · exact ⟨1,by rw [R.K_positive i h,one_smul],one_mul _⟩

include he hd in
theorem coeff_sq (i : R.Weight) : R.coeff i * R.coeff i = 1 := by
  have h : C.B (R.weights i) (K C (R.weights i)) = 1 := by
    have hh := R.weights_h i i
    rw [ite_eq_left rfl,ClassicalSpace.h,C.L_move,hd,one_mul,← C.comm] at hh
    exact hh
  obtain ⟨c,hc,hs⟩ := R.K_sign he hd i
  rw [hc,LinearMap.BilinForm.smul_right] at h
  have hv : R.coeff i = c :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hs) (h.trans hs.symm)
  rw [hv,hs]

include he in
theorem coeff_partner (i : R.Weight) : R.coeff (R.partner i) = R.coeff i := by
  rw [coeff,coeff,R.partner_sq,C.B_swap,he,one_mul]

include he hd in
theorem coeff_real (i : R.Weight) : R.coeff (R.bar i) = R.coeff i := by
  have h : C.ε*C.d = 1 := by rw [he,hd,one_mul]
  rw [coeff,← R.commute,← R.J_weights h,← R.J_weights h,C.B_J]
  change conj (R.coeff i) = R.coeff i
  rcases mul_self_eq_one_iff.mp (R.coeff_sq he hd i) with h|h <;> simp [h]

def data (he : C.ε = 1) (hd : C.d = 1) : FormData R.Weight where
  partner := R.partner
  real := R.bar
  partner_sq := R.partner_sq
  real_sq := R.bar_sq
  commute := R.commute
  b := R.coeff
  j _ := 1
  b_sq := R.coeff_sq he hd
  j_sq _ := one_mul _
  b_partner := R.coeff_partner he
  j_partner _ := rfl
  b_real := R.coeff_real he hd
  j_real _ := rfl

end Element

end BMSZ.Counting.RealMatrix.Regular
