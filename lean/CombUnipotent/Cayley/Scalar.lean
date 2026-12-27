import CombUnipotent.Cayley.Standard
import CombUnipotent.Cayley.Hom
import CombUnipotent.Classical.Weights

/-! # The standard module of degree n in divided powers, Construction (9.1) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

/-- The positive real line, used as the multiplicity of a single string. -/
def unitLine : ClassicalSpace ℂ where
  ε := 1
  d := 1
  ε_sq := mul_one _
  d_sq := mul_one _
  B := LinearMap.mul ℂ ℂ
  J := (starLinearEquiv ℂ).toLinearMap
  L := LinearMap.id
  B_swap x y := (mul_comm y x).trans (one_mul _).symm
  J_sq x := by simp
  L_sq x := (one_smul ℂ x).symm
  B_J x y := (map_mul (starRingEnd ℂ) x y).symm
  B_L _ _ := rfl
  comm _ := rfl
  pos x hx := by
    change 0 < (x * conj x).re
    rw [mul_conj,ofReal_re]
    exact normSq_pos.mpr hx

/-- Slot j is the monomial X^(n-j) Y^j divided by j!. -/
abbrev Std (n : ℕ) := Fin (n+1) → ℂ

def space (n : ℕ) := Block.metric unitLine n

def triple (n : ℕ) : Normal (space n) := Block.standard unitLine n

variable {n : ℕ}

theorem epsilon (n : ℕ) : (space n).ε = (-1)^n := one_mul _
theorem dot (n : ℕ) : (space n).d = (-1)^n := one_mul _

theorem real_apply (x : Std n) (i) : (space n).J x i = conj (x i) := rfl

theorem L_apply (x : Std n) (i) : (space n).L x i = Block.coef i * x i.rev := rfl

theorem B_apply (x y : Std n) :
    (space n).B x y = ∑ i, weight i * (x i * y i.rev) := rfl

theorem invariant (a : Sl) (x y : Std n) :
    (space n).B ((triple n).hom a x) y + (space n).B x ((triple n).hom a y) = 0 :=
  (triple n).skew a x y

theorem positive (x : Std n) (h : x ≠ 0) :
    0 < ((space n).B ((space n).L x) ((space n).J x)).re :=
  (space n).pos x h

theorem trace_even (m : ℕ) : trace ℂ _ (space (2*m)).S = 1 := by
  let k : Fin (2*m+1) := ⟨m,by omega⟩
  have hk : k.rev = k := Fin.ext (by rw [Fin.val_rev]; simp only [k]; omega)
  have hs : (-1 : ℂ)^(2*m) = 1 := by rw [pow_mul]; simp
  have hw : Block.coef k = 1 := by
    rw [Block.coef,Block.ratio,hk,div_self (by positivity),ofReal_one,mul_one,
      weight,show 2*m/2=m by omega]
    exact StringSpace.signs m
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _),Matrix.trace,Finset.sum_eq_single k]
  · rw [Matrix.diag_apply,toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
      ClassicalSpace.S,LinearMap.smul_apply,Pi.smul_apply,dot,hs,L_apply,hk,hw,
      Pi.single_eq_same]
    simp [phase]
  · intro i _ hi
    have hni : i.rev ≠ i := fun h ↦ hi (Fin.ext (by
      have h' := congrArg Fin.val h
      rw [Fin.val_rev] at h'
      simp only [k]
      omega))
    rw [Matrix.diag_apply,toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
      ClassicalSpace.S,LinearMap.smul_apply,Pi.smul_apply,L_apply,Pi.single_eq_of_ne hni,
      mul_zero,smul_zero]
  · simp

theorem signature_even (m : ℕ) : (space (2*m)).gradingSignature = (m+1,m) := by
  have hd := (space (2*m)).gradingSignature_sum
  have he := (space (2*m)).trace_S.symm.trans (trace_even m)
  rw [sub_eq_iff_eq_add] at he
  have he' : (space (2*m)).gradingSignature.1 = 1 + (space (2*m)).gradingSignature.2 := by
    exact_mod_cast he
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  exact Prod.ext (by simp; omega) (by simp; omega)

theorem signature_odd (m : ℕ) : (space (2*m+1)).gradingSignature = (m+1,m+1) := by
  have hd := (space (2*m+1)).gradingSignature_sum
  have he := (space (2*m+1)).gradingSignature_eq_of_d_neg
    (by rw [dot,pow_succ,pow_mul]; simp)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  exact Prod.ext (by simp; omega) (by simp; omega)

end St

end BMSZ.Cayley
