import CombUnipotent.AC.HomCentralActions

/-!
# Evaluation of the two central operators on joint highest lines

The coefficient on the smaller side uses the antipode before moving
the word. A rightmost upper generator then acts on the left, where
Fischer transposition places its raising direction on the test vector.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical ComplexConjugate

open Howe Howe.JointTest Analysis.SectionTen.Moment Fock
open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic IdealTransfer
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n N : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))

def oscillatorWeight (d : ℕ) (r : Fin n → ℕ) (i : Fin n) : ℂ :=
  (r i : ℂ) + d / 2 + halfRoot n i

theorem left_evaluation (x : Center N) (p q : Poly (Fin N × Fin n))
    (r : Fin N → ℕ)
    (hr : ∀ i j : Fin N, i < j → direction (rowLine i) (rowLine j) p = 0)
    (hd : ∀ i, direction (rowLine i) (rowLine i) p = (r i : ℂ) • p) :
    pairing (leftMap b (letters_ccr b) x.val p) q =
      charAt (oscillatorWeight n r) x * pairing p q := by
  let A := leftMap b (letters_ccr b)
  let F := coefficient A p q
  have hf (v : Family.linear.U N) : F v = pairing (A v p) q := rfl
  have hu (v : Family.linear.U N) (i j : Fin N) (h : i < j) :
      F (v * generator i j) = 0 := by
    rw [hf,map_mul,mul_apply_eq_comp,left_direction,hr _ _ h,ite_eq_right h.ne,
      add_zero,map_zero,zero_left]
  have he (v : Family.linear.U N) (i : Fin N) :
      F (v * generator i i) = (oscillatorWeight n r i - halfRoot N i) * F v := by
    rw [hf,hf,map_mul,mul_apply_eq_comp,left_direction,hd,ite_eq_left rfl,← add_smul,
      map_smul,smul_left,oscillatorWeight,add_sub_cancel_right]
  have h := read_center (oscillatorWeight n r) F hu he x
  rw [hf,hf,map_one,one_apply_eq_self] at h
  exact h

theorem right_evaluation (y : Center n) (p q : Poly (Fin N × Fin n))
    (c : Fin n → ℕ)
    (hc : ∀ i j : Fin n, i < j → direction (colLine i) (colLine j) q = 0)
    (hd : ∀ i, direction (colLine i) (colLine i) q = (c i : ℂ) • q) :
    pairing (rightMap b (letters_ccr b) (reverseCenter y).val p) q =
      charAt (oscillatorWeight N c) y * pairing p q := by
  let A := rightMap b (letters_ccr b)
  let S := antipode (Family.linear.Lie n)
  let F := (coefficient A p q).comp S
  have hf (v : Family.linear.U n) : F v = pairing (A (S v) p) q := rfl
  have step (v : Family.linear.U n) (i j : Fin n) :
      F (v * generator i j) =
        pairing (A (S v) p) (direction (colLine i) (colLine j) q +
          if i = j then ((N:ℂ)/2) • q else 0) := by
    rw [hf,antipode_mul,show S (generator i j) = -generator i j from
      antipode_letter (Family.linear.Lie n) (entry i j),map_mul,map_neg,mul_apply_eq_comp,
      LinearMap.neg_apply,← neg_one_smul ℂ,smul_left,right_adjoint,right_direction,
      ← neg_one_smul ℂ (_ + _),smul_right,map_neg,map_one,neg_one_mul,neg_one_mul,neg_neg]
  have hu (v : Family.linear.U n) (i j : Fin n) (h : i < j) :
      F (v * generator i j) = 0 := by
    rw [step,hc _ _ h,ite_eq_right h.ne,add_zero,zero_right]
  have he (v : Family.linear.U n) (i : Fin n) :
      F (v * generator i i) = (oscillatorWeight N c i - halfRoot n i) * F v := by
    rw [step,hd,ite_eq_left rfl,← add_smul,smul_right,hf,oscillatorWeight,add_sub_cancel_right]
    simp only [map_add,map_natCast,map_div₀,map_ofNat]
  have h := read_center (oscillatorWeight N c) F hu he y
  rw [hf,hf,show S 1 = 1 from antipode_one _,map_one,one_apply_eq_self] at h
  exact h

end BMSZ.AC.TypeA
