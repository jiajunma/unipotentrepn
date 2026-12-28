import CombUnipotent.Theory.SiegelCongruenceWeights

/-! # Recognizing the unique highest polynomial -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x : Fin n → ℤ} {p q : Poly (Slot (Fin n))} {a : ℤ}

theorem positive_weight (h : Highest p (fun r ↦ (2 * (x r : ℂ)))) (hn : p ≠ 0) (i : Fin n) :
    0 ≤ x i := by
  obtain ⟨m,hm⟩ := lead Pivot hn
  have he := degree_eq hm.1 (h.weight i)
  have h' : (degree m i : ℤ) = 2*x i := by exact_mod_cast he
  omega

theorem canonical (h : Highest p (fun r ↦ (2 * (x r : ℂ)))) (hn : p ≠ 0)
    (hx : Antitone x) : ∃ q, Model q x ∧ ∃ c : ℂ, p = c • q := by
  let d := ∑ i, (x i).toNat
  have hu (i : Fin n) : (x i).toNat ≤ d :=
    Finset.single_le_sum (f := fun j ↦ (x j).toNat) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨q,hq⟩ := build hx d (fun i ↦ ⟨positive_weight h hn i,by have := hu i; omega⟩)
  exact ⟨q,hq,SiegelSymmetric.unique hq.highest h hq.ne⟩

end BMSZ.Theory.SiegelCongruence
