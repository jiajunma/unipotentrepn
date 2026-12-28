import CombUnipotent.Theory.GoodIntegralOscillatorSkewLeading

/-! # The forbidden leading variables in a highest polynomial -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable {D : ι → Prop} {p : Poly ι} {m d : ι →₀ ℕ} {i : ι}

theorem above (h : Lead D p m) (hd : score D m < score D d) :
    p.coeff d = 0 := by
  by_contra he
  exact (h.2 _ he).not_gt hd

theorem exclusion (h : Lead D p m) (hd : score D m < score D d) (hi : ¬ D i) (j : ι) :
    (pderiv j p * X i).coeff d = 0 := by
  rw [coeff_mul_X']
  split
  · rename_i hx
    have he : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)))
    have hs := congrArg (score D) he
    rw [score_add,score_single,ite_eq_right hi,add_zero] at hs
    rw [coeff_pderiv,above h (d := d - Finsupp.single i 1 + Finsupp.single j 1)
      (by rw [score_add,hs]; exact hd.trans_le (Nat.le_add_right _ _)),
      zero_mul]
  rfl

theorem advance {j : ι} (hi : ¬ D i) (hj : D j) (d : ι →₀ ℕ) :
    score D (d + Finsupp.single i 1) < score D (d + Finsupp.single j 1) := by
  rw [score_add,score_add,score_single,score_single,ite_eq_right hi,ite_eq_left hj,add_zero]
  exact Nat.lt_succ_self _

omit [Fintype ι] in
theorem killed (hm : p.coeff m ≠ 0) (hi : pderiv i p = 0) : m i = 0 := by
  by_contra hx
  obtain ⟨d,rfl⟩ := cut hx
  have he := (detected p d i).mpr hm
  simp [hi] at he

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
