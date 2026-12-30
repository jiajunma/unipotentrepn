import CombUnipotent.AC.HomDetection
import CombUnipotent.AC.HomModel

/-! # Fischer adjoints of all words in the two rectangular actions -/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical ComplexConjugate

open Howe Howe.JointTest
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n N : ℕ} {ι : Type} [Fintype ι]

theorem HasFischerAdjoint.add {S T : End ℂ (Poly ι)}
    (hs : HasFischerAdjoint S) (ht : HasFischerAdjoint T) : HasFischerAdjoint (S+T) := by
  intro q
  obtain ⟨x,hx⟩ := hs q
  obtain ⟨y,hy⟩ := ht q
  refine ⟨x+y,fun v ↦ ?_⟩
  rw [LinearMap.add_apply,add_left,hx,hy,add_right]

theorem HasFischerAdjoint.neg {T : End ℂ (Poly ι)} (h : HasFischerAdjoint T) :
    HasFischerAdjoint (-T) := by
  intro q
  obtain ⟨x,hx⟩ := h q
  refine ⟨(-1 : ℂ) • x,fun v ↦ ?_⟩
  rw [LinearMap.neg_apply,← neg_one_smul ℂ (T v),smul_left,hx,smul_right,map_neg,map_one]

theorem word_adjoint (A : Family.linear.U n →ₐ[ℂ] End ℂ (Poly ι))
    (h : ∀ i j, HasFischerAdjoint (A (generator i j))) (x : Family.linear.U n) :
    HasFischerAdjoint (A x) := by
  induction x using matrix_induction with
  | gen i j => exact h i j
  | scalar c =>
    intro q
    refine ⟨conj c • q,fun v ↦ ?_⟩
    rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,LinearMap.smul_apply,one_apply_eq_self,
      smul_left,smul_right,starRingEnd_self_apply]
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | mul x y hx hy =>
    intro q
    obtain ⟨p,hp⟩ := hx q
    obtain ⟨r,hr⟩ := hy p
    refine ⟨r,fun v ↦ ?_⟩
    rw [map_mul,mul_apply_eq_comp,hp,hr]

variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))

theorem left_direction (i j : Fin N) (p : Poly (Fin N × Fin n)) :
    leftMap b (letters_ccr b) (generator i j) p =
      direction (rowLine i) (rowLine j) p + if i = j then ((n:ℂ)/2) • p else 0 := by
  rw [polynomial_left,direction]
  simp only [rowLine,mul_comm]

theorem right_direction (a c : Fin n) (p : Poly (Fin N × Fin n)) :
    rightMap b (letters_ccr b) (generator a c) p =
      -(direction (colLine c) (colLine a) p + if c = a then ((N:ℂ)/2) • p else 0) := by
  rw [polynomial_right,direction]
  simp only [colLine,mul_comm]

theorem left_adjoint (i j : Fin N) (p q : Poly (Fin N × Fin n)) :
    pairing (leftMap b (letters_ccr b) (generator i j) p) q =
      pairing p (leftMap b (letters_ccr b) (generator j i) q) := by
  rw [left_direction,left_direction,add_left,add_right,direction_transpose]
  by_cases e : i = j
  · subst j
    simp only [ite_true,smul_left,smul_right,map_div₀,map_natCast,map_ofNat]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),zero_left,zero_right]

theorem right_adjoint (a c : Fin n) (p q : Poly (Fin N × Fin n)) :
    pairing (rightMap b (letters_ccr b) (generator a c) p) q =
      pairing p (rightMap b (letters_ccr b) (generator c a) q) := by
  rw [right_direction,right_direction,← neg_one_smul ℂ (_ + _),smul_left,
    ← neg_one_smul ℂ (_ + _),smul_right,map_neg,map_one,
    add_left,add_right,direction_transpose]
  by_cases e : a = c
  · subst c
    simp only [ite_true,smul_left,smul_right,map_div₀,map_natCast,map_ofNat]
  rw [ite_eq_right e,ite_eq_right (Ne.symm e),zero_left,zero_right]

theorem difference_adjoint (x : Family.linear.U N) (y : Family.linear.U n) :
    HasFischerAdjoint (leftMap b (letters_ccr b) x - rightMap b (letters_ccr b) y) := by
  rw [sub_eq_add_neg]
  exact (word_adjoint _ (fun i j q ↦ ⟨_,fun v ↦ left_adjoint b i j v q⟩) x).add
    (word_adjoint _ (fun i j q ↦ ⟨_,fun v ↦ right_adjoint b i j v q⟩) y).neg

end BMSZ.AC.TypeA
