import CombUnipotent.Symmetric.MarkedUnitaryDelta
import CombUnipotent.Symmetric.MarkedFactors
import CombUnipotent.CountingProof.AConditions

/-!
# Type A coordinate tests on the shifted doubled weight

A conjugate linear pair contributes a difference to its circle. A unitary
pair contributes a sum. Passing from a genuine unitary character to an
ordinary one subtracts the half determinant, hence one in each doubled
coordinate. This file computes the integer conditions on those coordinates.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open BMSZ.TypeA Roots
open scoped Classical

variable {n : ℕ} (x : Marked n) (u cv : Bool) (o : S n)
  (C : Fin n → Fin n → Prop) (w : Fin n → ℤ)

def shifted (i : Fin n) : ℤ :=
  w i + x.delta2 u o C i - (u && cv).toNat

def circleTest (v : Fin n → ℤ) : Prop :=
  (∀ i, x.partner i ≠ i →
    Even (if u then v i + v (x.partner i) else v i - v (x.partner i))) ∧
  (u = true → ∀ i, x.partner i = i → Even (v i))

def compatible : Prop :=
  (∀ i, w i % 2 = w (x.partner i) % 2) ∧
  (u = true → ∀ i, x.partner i = i → w i % 2 ≠ goodBit n (unitaryLabel cv))

theorem pair_test (i : Fin n) (hi : x.partner i ≠ i) :
    let v := x.shifted u cv o C w
    Even (if u then v i + v (x.partner i) else v i - v (x.partner i)) ↔
      w i % 2 = w (x.partner i) % 2 := by
  have hj : x.partner (x.partner i) ≠ x.partner i := by rw [x.twice i]; exact hi.symm
  cases u
  · simp only [shifted, Bool.false_eq_true, ite_false, Int.even_iff, (x.linear_delta o C i).1]
    omega
  · simp only [shifted, ite_true, Int.even_iff, x.unitary_moved o C i hi,
      x.unitary_moved o C _ hj]
    omega

theorem single_test (i : Fin n) (hi : x.partner i = i) :
    Even (x.shifted true cv o C w i) ↔ w i % 2 ≠ goodBit n (unitaryLabel cv) := by
  have hd := x.unitary_delta o C i
  rw [ite_eq_left hi] at hd
  have htag : (goodBit n (unitaryLabel cv) : ℤ) = ((n : ℤ) + cv.toNat) % 2 := by
    cases cv <;> simp [goodBit, unitaryLabel, Int.natCast_emod]
  rw [htag, shifted, Bool.true_and, Int.even_iff]
  rw [Int.sub_emod, Int.add_emod, hd, Int.sub_emod (n : ℤ), Int.add_emod (n : ℤ)]
  omega

theorem period_test_iff : x.circleTest u (x.shifted u cv o C w) ↔ x.compatible u cv w := by
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : x.partner i = i
      · rw [hi]
      · exact (x.pair_test u cv o C w i hi).mp (hp i hi)
    · rintro rfl i hi
      exact (x.single_test cv o C w i hi).mp (hs rfl i hi)
  · rintro ⟨hp, hs⟩
    refine ⟨fun i hi ↦ (x.pair_test u cv o C w i hi).mpr (hp i), ?_⟩
    rintro rfl i hi
    exact (x.single_test cv o C w i hi).mpr (hs rfl i hi)

theorem linear_test {p : ℕ} (h : Coset p w) :
    x.circleTest false (x.shifted false false o C w) := by
  rw [period_test_iff]
  exact ⟨fun i ↦ (h i).trans (h (x.partner i)).symm, by simp⟩

theorem unitary_test {p : ℕ} (h : Coset p w) :
    x.circleTest true (x.shifted true cv o C w) ↔
      p ≠ goodBit n (unitaryLabel cv) ∨ x.perfect := by
  rw [period_test_iff]
  constructor
  · rintro ⟨_, hs⟩
    by_cases hp : p = goodBit n (unitaryLabel cv)
    · exact Or.inr fun i hi ↦ hs rfl i hi ((h i).trans (congrArg Nat.cast hp))
    exact Or.inl hp
  · intro ht
    refine ⟨fun i ↦ (h i).trans (h (x.partner i)).symm, fun _ i hi ↦ ?_⟩
    rw [h i, Ne, Nat.cast_inj]
    exact ht.resolve_right fun he ↦ he i hi

end BMSZ.Counting.Symmetric.Marked
