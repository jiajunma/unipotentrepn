import CombUnipotent.Howe.WeylConvolution

/-! # Lowest homogeneous term of the denominator by finite differences -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical
set_option maxHeartbeats 900000

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

/-- The finite numerator obtained from one mass by a list of root differences. -/
def rootWord : List R.positive → B.Weight → KGroup B.Weight
  | [], ν => irrBasis B.Weight ν
  | a :: l, ν => rootWord l ν - rootWord l (ν-a.val)

theorem rootWord_apply (l : List R.positive) (ν μ : B.Weight) :
    R.rootWord l ν μ = R.difference l (irrBasis B.Weight ν) μ := by
  induction l generalizing ν μ with
  | nil => rfl
  | cons a l ih =>
    rw [rootWord,sub_apply,ih,ih,R.difference_step]
    have he : (⇑(irrBasis B.Weight (ν-a.val)) : B.Weight → ℂ) =
        fun x ↦ irrBasis B.Weight ν (x - -a.val) := by
      funext x
      rw [B.delta,B.delta,eq_sub_iff_add_eq,sub_neg_eq_add]
    rw [he,R.difference_translate,sub_neg_eq_add]

def wordMoment (l : List R.positive) (ν : B.Weight) (H : B.h) (d : ℕ) : ℂ :=
  B.evaluatePowers d (R.rootWord l ν) H

theorem wordMoment_cons (l : List R.positive) (a : R.positive) (ν : B.Weight) (H : B.h)
    (d : ℕ) : R.wordMoment (a :: l) ν H d =
      R.wordMoment l ν H d - R.wordMoment l (ν-a.val) H d := by
  rw [wordMoment,rootWord,map_sub,Pi.sub_apply]
  rfl

theorem wordMoment_shift (l : List R.positive) (ν μ : B.Weight) (H : B.h) (d : ℕ) :
    R.wordMoment l (ν-μ) H d =
      ∑ k ∈ Finset.range (d+1), R.wordMoment l ν H k * (-μ H)^(d-k) * d.choose k := by
  induction l generalizing ν with
  | nil =>
    simp only [wordMoment, rootWord, B.evaluate_delta, Pi.pow_apply, LinearMap.sub_apply]
    rw [sub_eq_add_neg,add_pow]
  | cons a l ih =>
    rw [R.wordMoment_cons,sub_right_comm ν μ,ih,ih,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [R.wordMoment_cons,sub_mul,sub_mul]

/-- One more difference removes the highest degree term exactly. -/
theorem wordMoment_step (l : List R.positive) (a : R.positive) (ν : B.Weight)
    (H : B.h) (d : ℕ) :
    R.wordMoment (a :: l) ν H d =
      -∑ k ∈ Finset.range d, R.wordMoment l ν H k * (-a.val H)^(d-k) * d.choose k := by
  rw [R.wordMoment_cons,R.wordMoment_shift,Finset.sum_range_succ,Nat.sub_self,
    pow_zero,Nat.choose_self,Nat.cast_one,mul_one,mul_one]
  abel

theorem wordMoment_lower (l : List R.positive) (ν : B.Weight) (H : B.h)
    (d : ℕ) (hd : d < l.length) : R.wordMoment l ν H d = 0 := by
  induction l generalizing d with
  | nil => simp at hd
  | cons a l ih =>
    rw [R.wordMoment_step,Finset.sum_eq_zero,neg_zero]
    intro k hk
    rw [ih k (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ hd)),
      zero_mul,zero_mul]

theorem wordMoment_first (l : List R.positive) (ν : B.Weight) (H : B.h) :
    R.wordMoment l ν H l.length =
      (l.length.factorial : ℂ) * (l.map fun a ↦ a.val H).prod := by
  induction l with
  | nil =>
    simp only [wordMoment,rootWord,B.evaluate_delta,Pi.pow_apply,List.length_nil,pow_zero,
      Nat.factorial_zero,Nat.cast_one,List.map_nil,List.prod_nil,mul_one]
  | cons a l ih =>
    rw [List.length_cons,R.wordMoment_step,Finset.sum_range_succ,Finset.sum_eq_zero
      (f := fun k ↦ R.wordMoment l ν H k * (-a.val H)^(l.length+1-k) * ↑((l.length+1).choose k))]
    · rw [ih,Nat.add_sub_cancel_left,pow_one,Nat.choose_succ_self_right,
        List.map_cons,List.prod_cons,Nat.factorial_succ,Nat.cast_mul]
      ring
    intro k hk
    rw [R.wordMoment_lower _ _ _ _ (Finset.mem_range.mp hk),zero_mul,zero_mul]

variable [Fintype R.weyl]

theorem altMoment_denominator (H : B.h) (d : ℕ) :
    R.altMoment R.rho H d =
      R.wordMoment (Finset.univ : Finset R.positive).toList R.rho H d := by
  rw [← R.altMoment_apply,wordMoment]
  have e : R.rootWord (Finset.univ : Finset R.positive).toList R.rho = R.alternant R.rho := by
    ext μ
    rw [R.rootWord_apply]
    exact congrFun R.weyl_denominator μ
  rw [e]

theorem denominator_lower (H : B.h) (d : ℕ) (hd : d < Fintype.card R.positive) :
    R.altMoment R.rho H d = 0 := by
  rw [R.altMoment_denominator]
  exact R.wordMoment_lower _ _ _ _ (by simpa only [Finset.length_toList, Finset.card_univ])

theorem denominator_first (H : B.h) :
    R.altMoment R.rho H (Fintype.card R.positive) =
      ((Fintype.card R.positive).factorial : ℂ) * ∏ a : R.positive, a.val H := by
  rw [R.altMoment_denominator]
  simpa only [Finset.length_toList,Finset.card_univ,Finset.prod_map_toList] using
    R.wordMoment_first (Finset.univ : Finset R.positive).toList R.rho H

end Flag.Roots

end BMSZ.Counting.Continuation.AV
