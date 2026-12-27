import CombUnipotent.Cartans.RealMatrixUnit

/-! # Eigenvectors compatible with conjugation for all four real structures -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

variable {x : V} {μ : ℂ}

theorem real_requires_involution (h : R.op.HasEigenvector μ x) (hi : μ.im = 0) :
    C.ε * C.d = 1 := by
  have he := R.J_weight (HasEigenvector.apply_eq_smul h)
  rw [Complex.conj_eq_iff_im.mpr hi] at he
  obtain ⟨c,hc⟩ := proportional R.simple h he
  have hs := C.J_sq x
  rw [hc,map_smulₛₗ,hc,smul_smul] at hs
  have hz : conj c * c = C.ε * C.d := smul_left_injective ℂ h.2 hs
  have hd : C.ε * C.d * (C.ε * C.d) = 1 := by
    rw [mul_mul_mul_comm,C.ε_sq,C.d_sq,mul_one]
  rcases mul_self_eq_one_iff.mp hd with hh|hh
  · exact hh
  · rw [hh,mul_comm,Complex.mul_conj] at hz
    have hu := congrArg Complex.re hz
    simp only [Complex.ofReal_re,Complex.neg_re,Complex.one_re] at hu
    linarith [Complex.normSq_nonneg c]

theorem unit (i : R.Weight) :
    ∃ x, R.op.HasEigenvector i.val x ∧ C.h x x = 1 ∧ (i.val.im = 0 → C.J x = x) := by
  by_cases h : C.ε * C.d = 1
  · exact R.unit_exists h i
  obtain ⟨x,hx⟩ := R.exists_vector i
  obtain ⟨c,hc⟩ := normalize hx.2 C
  refine ⟨(c:ℂ) • x,⟨mem_eigenspace_iff.mpr ?_,?_⟩,hc,
    fun hi ↦ (h (R.real_requires_involution hx hi)).elim⟩
  · rw [map_smul,HasEigenvector.apply_eq_smul hx,smul_comm]
  · intro hz
    simp [hz,ClassicalSpace.h] at hc

def raw (i : R.Weight) : V := (R.unit i).choose

theorem raw_spec (i : R.Weight) : R.op.HasEigenvector i.val (R.raw i) ∧
    C.h (R.raw i) (R.raw i) = 1 ∧ (i.val.im = 0 → C.J (R.raw i) = R.raw i) :=
  (R.unit i).choose_spec

def vector (i : R.Weight) : V :=
  if i.val.im < 0 then C.J (R.raw (R.bar i)) else R.raw i

def j (i : R.Weight) : ℂ := if i.val.im < 0 then C.ε * C.d else 1

theorem vector_h (i : R.Weight) : C.h (R.vector i) (R.vector i) = 1 := by
  rw [vector]
  split
  · rw [h_J,(R.raw_spec _).2.1,map_one]
  · exact (R.raw_spec i).2.1

theorem vector_weight (i : R.Weight) : R.op (R.vector i) = i.val • R.vector i := by
  rw [vector]
  split
  · rw [R.J_weight (HasEigenvector.apply_eq_smul (R.raw_spec _).1),R.bar_val,
      starRingEnd_apply,starRingEnd_apply,star_star]
  · exact HasEigenvector.apply_eq_smul (R.raw_spec i).1

theorem vector_J (i : R.Weight) : C.J (R.vector i) = R.j i • R.vector (R.bar i) := by
  rcases lt_trichotomy i.val.im 0 with h|h|h
  · rw [vector,ite_eq_left h,C.J_sq,j,ite_eq_left h,vector,R.bar_val,
      Complex.conj_im,ite_eq_right (not_lt.mpr (neg_nonneg.mpr h.le))]
  · simp only [vector,j,h,lt_self_iff_false,ite_false,one_smul,(R.real_weight i).mpr h]
    exact (R.raw_spec i).2.2 h
  · rw [vector,ite_eq_right h.not_gt,j,ite_eq_right h.not_gt,one_smul,vector,R.bar_val,
      Complex.conj_im,ite_eq_left (neg_neg_of_pos h),R.bar_sq]

end Element

end BMSZ.Counting.RealMatrix.Regular
