import CombUnipotent.Specht.EvenDegree
import Mathlib.GroupTheory.Perm.Centralizer

/-! # Counting fixed-point-free involutions by their cycle type -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv

/-- A matching, represented by its interchange permutation. -/
abbrev Pairing (n : ℕ) := {g : Perm (Fin n) // g * g = 1 ∧ ∀ i, g i ≠ i}

theorem cycle_type (m : Pairing n) :
    m.val.cycleType = Multiset.replicate (n / 2) 2 := by
  have e : m.val.supportFinset = univ := by
    ext x
    simp only [Perm.mem_supportFinset_iff,mem_univ,iff_true]
    exact m.prop.2 x
  have c := Perm.cycleType_of_pow_prime_eq_one (show m.val ^ 2 = 1 by rw [pow_two,m.prop.1])
  have hc := m.val.sum_cycleType
  rw [e,card_univ,Fintype.card_fin,c,Multiset.sum_replicate,smul_eq_mul] at hc
  exact c.trans (by congr 1; omega)

theorem conjugate (x y : Pairing n) : IsConj x.val y.val :=
  Perm.isConj_iff_cycleType_eq.mpr ((cycle_type x).trans (cycle_type y).symm)

theorem doubled_factorial (t : ℕ) :
    evenDegree (2*t) * (2^t * t.factorial) = (2*t).factorial := by
  induction t with
  | zero => simp [zero_even]
  | succ t ih =>
    rw [Nat.mul_succ,even_step,pow_succ,Nat.factorial_succ t,
      Nat.factorial_succ (2*t+1),Nat.factorial_succ (2*t),← ih]
    ring

theorem match_bound (t : ℕ) :
    Fintype.card (Pairing (2*t)) ≤ evenDegree (2*t) := by
  let l := Multiset.replicate t 2
  let L := (univ : Finset (Perm (Fin (2*t)))).filter fun g ↦ g.cycleType = l
  have h : Fintype.card (Pairing (2*t)) ≤ #L := by
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun x ↦ ⟨x.val,mem_filter.mpr
      ⟨mem_univ _,by simpa [l] using cycle_type x⟩⟩)
    exact fun x y he ↦ Subtype.ext (congrArg (fun z : ↥L ↦ z.val) he)
  refine h.trans_eq ?_
  have eq := Perm.card_of_cycleType_mul_eq (Fin (2*t)) l
  have hs : l.sum = 2*t := by simp [l,mul_comm]
  have hp : l.prod = 2^t := Multiset.prod_replicate _ _
  have hc : (∏ i ∈ l.toFinset, (l.count i).factorial) = t.factorial := by
    unfold l
    rw [Multiset.toFinset_replicate]
    split
    · subst t; simp
    · rw [prod_singleton,Multiset.count_replicate_self]
  have ha : ∀ i ∈ l, 2 ≤ i := by
    intro i hi
    rw [(Multiset.eq_of_mem_replicate hi)]
  rw [Fintype.card_fin,hs,hp,hc,ite_eq_left ⟨le_rfl,ha⟩,Nat.sub_self,
    Nat.factorial_zero,one_mul] at eq
  exact Nat.mul_right_cancel (by positivity) (eq.trans (doubled_factorial t).symm)

end BMSZ.Counting.Matching
