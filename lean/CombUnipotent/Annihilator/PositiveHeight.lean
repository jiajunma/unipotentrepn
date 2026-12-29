import CombUnipotent.Annihilator.CartanPolynomial
import CombUnipotent.Annihilator.Dominance

/-! # A strictly positive Cartan direction by averaging -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def PositiveDirection : Prop := ∃ x : B.h, ∀ a : R.positive, 1 ≤ (a.val x).re

section
variable [Fintype R.weyl]

def direction (q : B.Weight) : B.h :=
  ∑ w : R.weyl, ∑ α ∈ R.positive,
    ((w.val q (R.coroot α)).re : ℂ) • R.transpose w (R.coroot α)

theorem direction_eval (q μ : B.Weight) :
    (μ (R.direction q)).re = R.pairing μ q := by
  simp only [direction,map_sum,Complex.re_sum,map_smul,smul_eq_mul,R.transpose_eval,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pairing,mul_comm]

end

/-- Scale by the sum of the positive reciprocals. The same expression
works in rank zero. -/
theorem normalized {H : B.h} (h : ∀ a : R.positive, 0 < (a.val H).re) :
    R.PositiveDirection := by
  let k := ∑ a : R.positive, (a.val H).re⁻¹
  refine ⟨(k : ℂ) • H,fun a ↦ ?_⟩
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have he : (a.val H).re⁻¹ ≤ k :=
    Finset.single_le_sum (f := fun b : R.positive ↦ (b.val H).re⁻¹)
      (fun b _ ↦ inv_nonneg.mpr (h b).le) (Finset.mem_univ a)
  simpa only [inv_mul_cancel₀ (h a).ne'] using mul_le_mul_of_nonneg_right he (h a).le

theorem positive_direction (Q : R.Lattice) (h : RootGeometry R) : R.PositiveDirection := by
  have := h.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨q,hq,hr,hd⟩ := h.dominant 0
  rw [zero_add] at hr hd
  apply R.normalized (H := R.direction q)
  intro a
  rw [R.direction_eval]
  exact R.pairing_dom (Q.integral (Q.roots hq)) hr hd a

end BMSZ.Counting.Continuation.AV.Flag.Roots
