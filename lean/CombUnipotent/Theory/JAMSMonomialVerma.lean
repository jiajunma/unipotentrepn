import CombUnipotent.Theory.JAMSMonomialAction
import CombUnipotent.Theory.JAMSSingleWeightProofs

/-! # The Verma relations on the distinguished formal monomial -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Quadratic UniversalEnvelopingAlgebra

/-- Put the singleton first. The length m string is decreasing. -/
def singletonFirst (m : ℕ) : List ℤ :=
  0 :: (UnitaryLift.row m).sort (· ≥ ·)

/-- The total degree is minus half the dimension. -/
def initialExponent (m : ℕ) (i : Fin (m + 1)) : ℂ :=
  if i.val = 0 then -((m : ℂ) + 1) / 2 else 0

def initialVector (m : ℕ) : Monomials (m + 1) := symbol (initialExponent m)

theorem initial_nonzero (m : ℕ) : initialVector m ≠ 0 :=
  basis_nonzero (initialExponent m)

theorem singleton_length (m : ℕ) : (singletonFirst m).length = m + 1 := by
  cases m with
  | zero => simp [singletonFirst, UnitaryLift.row]
  | succ k => simp [singletonFirst, TrivialWeight.ordered_string k]

theorem sorted_entry {m : ℕ} (i : Fin m) :
    ((UnitaryLift.row m).sort (· ≥ ·)).getD i.val 0 = Family.linear.twiceRho m i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [TrivialWeight.ordered_string]
    exact TrivialWeight.string_entry i

theorem initial_weight {m : ℕ} (i : Fin (m + 1)) :
    ((((singletonFirst m).getD i.val 0 - Family.linear.twiceRho (m + 1) i.val : ℤ) : ℂ) / 2) =
      initialExponent m i + 1 / 2 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (((0 : ℤ) - Family.linear.twiceRho (m + 1) 0 : ℤ) : ℂ) / 2 =
      -((m : ℂ) + 1) / 2 + 1 / 2
    simp only [Family.twiceRho, Nat.cast_add, Nat.cast_one]
    exact leading_weight m
  · have h : (singletonFirst m).getD j.succ.val 0 = Family.linear.twiceRho m j.val :=
      sorted_entry j
    rw [h]
    simp only [Family.twiceRho, Fin.val_succ, Nat.cast_add, Nat.cast_one, initialExponent,
      Nat.succ_ne_zero, if_false]
    exact remaining_weight m j.val

theorem singleton_weight {m : ℕ} (x : Family.linear.Lie (m + 1)) :
    Family.weight (singletonFirst m) x =
      ∑ i : Fin (m + 1), (initialExponent m i + 1 / 2) * x.val i i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [singleton_length, if_pos i.isLt, initial_weight]

theorem initial_upper {m : ℕ} (i j : Fin (m + 1)) (hij : i < j) :
    shiftedEntry i j (initialVector m) = 0 := by
  have hj : j.val ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) hij)
  exact shifted_kill i j hij.ne _ (if_neg hj)

theorem initial_eigen {m : ℕ} (x : Family.linear.Lie (m + 1))
    (hu : ∀ i j, j < i → x.val i j = 0) :
    monomialAction (m + 1) (ι ℂ x) (initialVector m) =
      Family.weight (singletonFirst m) x • initialVector m := by
  rw [monomialAction, lift_ι_apply, singleton_weight]
  exact upper_action_sum shiftedEntry (initialVector m) (fun i ↦ initialExponent m i + 1 / 2)
    (fun i ↦ shifted_diagonal i (initialExponent m)) initial_upper x.val hu

theorem initial_verma {m : ℕ} {u : Family.linear.U (m + 1)}
    (hu : u ∈ Family.linear.verma (m + 1) (singletonFirst m)) :
    monomialAction (m + 1) u (initialVector m) = 0 := by
  refine span_kills_vector (monomialAction (m + 1)) (initialVector m) _ ?_ u hu
  rintro a ⟨x, hx, rfl⟩
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, initial_eigen x hx]
  exact sub_self _

end BMSZ.Theory.Paper.JAMS.Minimal
