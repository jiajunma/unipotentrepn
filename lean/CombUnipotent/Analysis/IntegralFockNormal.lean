import CombUnipotent.Analysis.IntegralFockWeyl

/-! # Normal ordering from commutators with the coordinate multipliers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MvPolynomial Finset
open scoped Classical TensorProduct

variable {ι : Type*}

theorem constant_of_deriv (p : Pol ι) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split
  · subst m
    rfl
  next hn =>
    have h₀ : ∃ i, m i ≠ 0 := by
      by_contra! he
      exact hn (Finsupp.ext he)
    obtain ⟨i,hi⟩ := h₀
    have hl : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have he := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    simp only [h,AddMonoidAlgebra.coeff_zero,zero_apply,tsub_add_cancel_of_le hl] at he
    have nz (n : ℕ) : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp he.symm).resolve_right (nz _)

variable [Fintype ι] (D : Module.End ℂ (Pol ι)) (b : ι → ι → ℂ)

/-- In an off-diagonal symplectic direction, the commutator with a creation
operator is a constant linear combination of annihilators. -/
def OffDiagonal (D : Module.End ℂ (Pol ι)) (b : ι → ι → ℂ) : Prop :=
  ∀ i p, D (p * X i) = D p * X i + ∑ j, b i j • pderiv j p

theorem OffDiagonal.symmetric (h : OffDiagonal D b) (i j : ι) : b i j = b j i := by
  have he (k l : ι) : D (X l * X k) = (D 1 * X l) * X k + C (b k l) := by
    have hl := h l 1
    simp only [one_mul,pderiv_one,smul_zero,sum_const_zero,add_zero] at hl
    rw [h,hl,sum_eq_single l,pderiv_X_self,← C_mul',mul_one]
    · intro a _ ha
      rw [pderiv_X_of_ne ha.symm,smul_zero]
    simp
  have hm := he i j
  rw [mul_comm (X j),he j i,mul_right_comm,add_right_inj] at hm
  exact C_injective _ _ hm.symm

def correction (b : ι → ι → ℂ) (c : ℂ) : Tail ι :=
  ⟨c,fun _ _ ↦ 0,fun i j ↦ b i j / 2⟩

theorem correction_apply (c : ℂ) (p : Pol ι) :
    (correction b c).apply p =
      c • p + ∑ i, ∑ j, (b i j / 2) • pderiv i (pderiv j p) := by
  simp [correction,Tail.apply]

theorem correction_step (hb : ∀ i j, b i j = b j i) (c : ℂ) (k : ι) (p : Pol ι) :
    (correction b c).apply (p * X k) =
      (correction b c).apply p * X k + ∑ j, b k j • pderiv j p := by
  have hd (i j : ι) : pderiv i (pderiv j (p * X k)) =
      pderiv i (pderiv j p) * X k +
      (if k = i then pderiv j p else 0) + (if k = j then pderiv i p else 0) := by
    simp only [pderiv_mul,pderiv_X,Pi.single_apply,map_add]
    split_ifs <;> simp
  rw [correction_apply,correction_apply,add_mul,smul_mul_assoc]
  simp only [hd,smul_add,smul_ite,smul_zero,Finset.sum_add_distrib,
    Finset.sum_mul,smul_mul_assoc,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have he : ∑ i, ∑ j, (if k = i then (b i j / 2) • pderiv j p else 0) =
      ∑ j, (b k j / 2) • pderiv j p := by
    rw [sum_comm]
    simp
  rw [he]
  simp only [add_assoc,add_right_inj]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [hb i k,← add_smul,add_halves]

theorem OffDiagonal.normal (h : OffDiagonal D b) (q : Pol ι)
    (hd : ∀ i, pderiv i (D 1) = pderiv i q) :
    ∃ R : Tail ι, D = R.op q := by
  let c := (D 1 - q).coeff 0
  have he : D 1 = q + C c := by
    have hv := constant_of_deriv (D 1-q) fun i ↦ by rw [map_sub,hd,sub_self]
    exact (sub_eq_iff_eq_add.mp hv).trans (add_comm _ _)
  refine ⟨correction b c,LinearMap.ext fun p ↦ ?_⟩
  rw [Tail.op_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : Pol ι) = a • (1:Pol ι) by rw [← C_mul',mul_one],map_smul,he]
    simp only [correction_apply,(pderiv _).map_smul,pderiv_one,smul_zero,map_zero,sum_const_zero,
      add_zero,smul_add,mul_smul_comm,mul_one,smul_comm c a]
    rw [show c • (1:Pol ι) = C c by rw [← C_mul',mul_one]]
  | add p r hp hr =>
    rw [map_add,hp,hr,mul_add,correction_apply,correction_apply,correction_apply]
    simp only [map_add,smul_add,sum_add_distrib]
    abel
  | mul_X p i hp =>
    rw [h,hp,add_mul,correction_step b (h.symmetric D b),mul_assoc,add_assoc]

end BMSZ.Analysis.SectionTen.Moment.Fock
