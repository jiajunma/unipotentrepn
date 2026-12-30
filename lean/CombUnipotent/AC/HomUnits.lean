import CombUnipotent.AC.HomMatrix
import CombUnipotent.AC.HomContractions
import CombUnipotent.Theory.JAMSNormalProductProofs
import CombUnipotent.Theory.JAMSNormalProductIdentities

/-!
# The Lie laws of the rectangular actions

Sum the normal product calculation over the common spectator.
The right matrix action uses the negative transpose.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Theory.Paper.JAMS.Minimal Finset

variable {A : Type} [Ring A] [Algebra ℂ A] {N n : ℕ}

def rowOp (z d : Fin N × Fin n → A) (i j : Fin N) := ∑ a, z (i,a) * d (j,a)

def halfTrace (n : ℕ) (i j : Fin N) : A :=
  if i = j then ((n:ℂ)/2) • (1 : A) else 0

theorem halfTrace_central (n : ℕ) (i j : Fin N) (x : A) :
    (halfTrace n i j : A) * x = x * halfTrace n i j := by
  unfold halfTrace
  split <;> simp

theorem UnitLaw.half {q : Fin N → Fin N → A} (h : UnitLaw q) (n : ℕ) :
    UnitLaw (fun i j ↦ q i j + halfTrace n i j) := by
  intro i j k l
  exact (bracket_central_add (q i j) (q k l) _ _ (halfTrace_central n i j)
    (halfTrace_central n k l)).trans ((h i j k l).trans
      (trace_shift_cancels q (((n:ℂ)/2) • (1:A)) i j k l).symm)

omit [Algebra ℂ A] in
theorem UnitLaw.opposite {q : Fin N → Fin N → A} (h : UnitLaw q) :
    UnitLaw (fun i j ↦ -q j i) := by
  intro i j k l
  rw [neg_mul_neg,neg_mul_neg,h j i l k]
  simp only [@eq_comm _ i l,@eq_comm _ k j]
  split_ifs <;> abel

variable (z d : Fin N × Fin n → A)
  (hz : ∀ u v, z u * z v = z v * z u)
  (hd : ∀ u v, d u * d v = d v * d u)
  (hm : ∀ u v, d u * z v = z v * d u + if u = v then 1 else 0)

include hz hd hm in
omit [Algebra ℂ A] in
theorem entry_contractions (i j k l : Fin N × Fin n) :
    z i * d j * (z k * d l) - z k * d l * (z i * d j) =
      (if j = k then z i * d l else 0) - (if l = i then z k * d j else 0) :=
  bracket_from_normal (fun r s ↦ z r * d s) (fun r t s u ↦ z r * z t * (d s * d u))
    (normal_expansion z d hm)
    (fun r t s u ↦ normal_lower_swap z d hd r s t u)
    (fun r t s u ↦ normal_upper_swap z d hz r s t u) i j k l

include hz hd hm in
omit [Algebra ℂ A] in
theorem row_law : UnitLaw (rowOp z d) := by
  intro i j k l
  unfold rowOp
  calc
    _ = ∑ a, ∑ b, (z (i,a)*d (j,a) * (z (k,b)*d (l,b)) -
                    z (k,b)*d (l,b) * (z (i,a)*d (j,a))) := by
      simp only [sum_sub_distrib,← sum_mul,← mul_sum]
    _ = _ := by
      simp only [entry_contractions z d hz hd hm,sum_sub_distrib]
      rw [pair_collapse j k (fun a b ↦ z (i,a) * d (l,b))]
      congr 1
      rw [sum_comm]
      exact pair_collapse l i (fun b a ↦ z (k,b) * d (j,a))

include hz hd hm in
omit [Algebra ℂ A] in
theorem column_law : UnitLaw (rowOp (z ∘ Prod.swap) (d ∘ Prod.swap)) := by
  refine row_law _ _ (fun a b ↦ hz _ _) (fun a b ↦ hd _ _) ?_
  intro a b
  simp only [Function.comp_apply,hm,Prod.swap_injective.eq_iff]

include hz hd hm in
omit [Algebra ℂ A] in
theorem mixed_commute (i j : Fin N) (a b : Fin n) :
    Commute (rowOp z d i j) (rowOp (z ∘ Prod.swap) (d ∘ Prod.swap) b a) := by
  apply sub_eq_zero.mp
  unfold rowOp
  change (∑ c, z (i,c) * d (j,c)) * (∑ s, z (s,b) * d (s,a)) -
    (∑ s, z (s,b) * d (s,a)) * (∑ c, z (i,c) * d (j,c)) = 0
  calc
    _ = ∑ c, ∑ s, (z (i,c)*d (j,c) * (z (s,b)*d (s,a)) -
                    z (s,b)*d (s,a) * (z (i,c)*d (j,c))) := by
      simp only [sum_sub_distrib,← sum_mul,← mul_sum]
    _ = 0 := by
      simp only [entry_contractions z d hz hd hm]
      exact cross_collapse z d i j a b

end BMSZ.AC.TypeA
