import CombUnipotent.Theory.SiegelJacobiRow

/-! # The diagonal cofactor gives the preceding symmetric minor -/

noncomputable section

namespace BMSZ.Theory.SiegelJacobi
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric Matrix

variable {n : ℕ}

theorem trace_pick {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Entries (Fin n))) (i : ι) :
    (A * Matrix.single i i (1 : Entries (Fin n))).trace = A i i := by
  rw [Matrix.trace,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.diag_apply,Matrix.mul_single_apply_same,mul_one]
  intro j _ he
  rw [Matrix.diag_apply,Matrix.mul_single_apply_of_ne _ _ _ _ _ he]

theorem diagonal_change (i : Fin n) (k l : Fin (i.val+1)) :
    pderiv (diagonal i) (initial i.isLt k l) =
      Matrix.single (Fin.last i.val) (Fin.last i.val) (1 : Entries (Fin n)) k l := by
  have he (j : Fin (i.val+1)) : Fin.castLE i.isLt j = i ↔ j = Fin.last i.val :=
    ⟨fun h ↦ Fin.ext (congrArg (@Fin.val n) h),fun h ↦ by subst j; rfl⟩
  rw [Matrix.single_apply]
  by_cases hk : k = Fin.last i.val <;> by_cases hl : l = Fin.last i.val <;>
    simp [initial,entry,SiegelSymmetric.diagonal,pderiv_X,Pi.single_apply,he,hk,hl] <;> try grind
  rw [one_add_one_eq_two,← map_ofNat C 2,← map_mul,inv_mul_cancel₀ two_ne_zero,map_one]

theorem partial_minor (i : Fin n) :
    pderiv (diagonal i) (minor n (i.val+1)) = minor n i.val := by
  rw [minor_eq i.isLt,partial_det _ _ _ (diagonal_change i),trace_pick,
    Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last,pow_add,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_mul,minor_eq i.isLt.le]
  rfl

theorem positive (i : Fin n) {p : Entries (Fin n)} (hp : Flag (minor n) n p) :
    0 < (pairing (pderiv (diagonal i) (minor n (i.val+1)*p)) (minor n i.val*p)).re :=
  (minors n).positive i (partial_minor i) hp

end BMSZ.Theory.SiegelJacobi
