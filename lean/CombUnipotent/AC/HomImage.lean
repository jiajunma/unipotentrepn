import CombUnipotent.AC.HomEvaluation

/-!
# From a substitution on shifted characters to equal Weyl operators

The comparison only tests the restriction on highest weights.
The restriction itself is stated for every complex parameter.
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

/-- Prescribe the tail by its absolute index in the longer list. -/
def Restricts (t : ℕ → ℂ) (x : Center N) (y : Center n) : Prop :=
  ∀ (l : Fin N → ℂ) (s : Fin n → ℂ),
    (∀ i a, i.val = a.val → l i = s a) →
    (∀ i, n ≤ i.val → l i = t i.val) → charAt l x = charAt s y

/-- At index n + j this is the j-th coordinate of the extra rho string. -/
def rhoTail (N n i : ℕ) : ℂ := (Family.linear.twiceRho N i : ℂ) / 2 + n / 2

theorem rhoTail_add (n k : ℕ) (i : Fin k) :
    rhoTail (n+k) n (n+i.val) = halfRoot k i := by
  unfold rhoTail halfRoot Family.twiceRho
  push_cast
  ring

theorem matching_shift {r : Fin N → ℕ} {c : Fin n → ℕ}
    {i : Fin N} {a : Fin n} (he : i.val = a.val) (hw : (r i : ℂ) = c a) :
    oscillatorWeight n r i = oscillatorWeight N c a := by
  unfold oscillatorWeight halfRoot Family.twiceRho
  rw [hw,he]
  push_cast
  ring

theorem highest_substitution (hn : n ≤ N) {x : Center N} {y : Center n}
    (hf : Restricts (rhoTail N n) x y)
    (p : Poly (Fin N × Fin n)) (hp : p ≠ 0)
    (hr : ∀ i j : Fin N, i < j → direction (rowLine i) (rowLine j) p = 0)
    (hc : ∀ a d : Fin n, a < d → direction (colLine a) (colLine d) p = 0)
    (r : Fin N → ℕ) (c : Fin n → ℕ)
    (dr : ∀ i, direction (rowLine i) (rowLine i) p = (r i : ℂ) • p)
    (dc : ∀ a, direction (colLine a) (colLine a) p = (c a : ℂ) • p) :
    charAt (oscillatorWeight n r) x = charAt (oscillatorWeight N c) y := by
  obtain ⟨hm,ht⟩ := leading_weights hn hp hr hc
    (r := fun i ↦ (r i : ℂ)) (c := fun a ↦ (c a : ℂ)) dr dc
  apply hf
  · intro i a e
    apply matching_shift e
    rw [show i = a.castLE hn from Fin.ext e]
    exact hm a
  intro i hi
  rw [oscillatorWeight,ht i hi,zero_add,add_comm]
  rfl

theorem polynomial_identity (hn : n ≤ N) {x : Center N} {y : Center n}
    (hf : Restricts (rhoTail N n) x y) :
    leftMap b (letters_ccr b) x.val = rightMap b (letters_ccr b) (reverseCenter y).val := by
  apply sub_eq_zero.mp
  change differenceOp b x y = 0
  refine highest_test (difference_adjoint b _ _) (difference_row b x y)
    (difference_col b x y) ?_
  intro p hp hr hc r c dr dc
  have he := highest_substitution hn hf p hp hr hc r c dr dc
  let q := differenceOp b x y p
  have hu (a d : Fin n) (had : a < d) : direction (colLine a) (colLine d) q = 0 := by
    unfold q
    rw [← difference_col,hc _ _ had,map_zero]
  have hd (a : Fin n) : direction (colLine a) (colLine a) q = (c a : ℂ) • q := by
    unfold q
    rw [← difference_col,dc,map_smul]
  by_contra h
  apply nonzero (p := q) h
  change pairing ((leftMap b (letters_ccr b) x.val -
    rightMap b (letters_ccr b) (reverseCenter y).val) p) q = 0
  rw [LinearMap.sub_apply,sub_eq_add_neg,add_left,← neg_one_smul ℂ,smul_left,
    left_evaluation b x p q r hr dr,right_evaluation b y p q c hu hd,he,neg_one_mul,
    add_neg_cancel]

theorem transfer_restriction {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)
    (hn : n ≤ N) {x : Center N} {y : Center n} (hf : Restricts (rhoTail N n) x y) :
    leftAct b h x.val = rightAct b h (reverseCenter y).val :=
  polynomial_transfer b h _ _ (polynomial_identity b hn hf)

end BMSZ.AC.TypeA
