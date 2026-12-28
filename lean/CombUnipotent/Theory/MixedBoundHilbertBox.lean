import CombUnipotent.Theory.MixedBoundHilbertShift

/-! # Finite boxes of symbol monomials occur in the prescribed truncation -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


theorem monotone_truncation : Monotone (truncation B I) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [truncation]
  exact le_sup_left

theorem observation {p : Poly B.V} (h : Raises B I p n) :
    observed B I p ∈ truncation B I (n+1) := by
  have hm : observed B I 1 ∈ truncation B I 1 := by
    rw [truncation]
    apply mem_sup_right
    refine ⟨identity_term B,?_⟩
    exact congrArg ((graded_ideal B I.asIdeal).restrictScalars ℂ).mkQ
      (one_smul (Poly B.V) (identity_symbol B)).symm
  have he := h 1 _ hm
  rwa [← observed_mul,mul_one,add_comm] at he

variable {r : ℕ} (a : Fin r → Coordinate B.V) (v : Fin r → Fin (n+1))

def box := ∏ i, (MvPolynomial.X (R := ℂ) (a i)) ^ (v i).val

theorem box_occurs : observed B I (box B n a v) ∈ truncation B I (r*n+1) := by
  have h (s : Finset (Fin r)) :
      Raises B I (∏ i ∈ s, MvPolynomial.X (a i) ^ (v i).val) (∑ i ∈ s, (v i).val) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.sum_empty]
      intro j z hz
      rw [operate_one]
      exact hz
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact Raises.mul B I (X_power B I _ _) ih
  refine monotone_truncation B I ?_ (observation B I _ (h Finset.univ))
  have he := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
    (f := fun i ↦ (v i).val) (g := fun _ ↦ n) (fun i _ ↦ Nat.lt_succ_iff.mp (v i).isLt)
  simpa using he

end BMSZ.Theory.MixedBound
