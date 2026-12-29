import CombUnipotent.Theory.JAMSSymplecticReality
import CombUnipotent.Theory.JAMSSymplecticRealityProofs
import CombUnipotent.Theory.JAMSSymplecticRealityIdentities
import CombUnipotent.Theory.JAMSCompactContraction
import CombUnipotent.Theory.JAMSColumns

/-! # The quaternionic real structure on the two blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Matrix
open scoped ComplexConjugate

variable {m : ℕ}

/-- Exchange the two copies using precisely the ordering of quaternionColumns. -/
def exchange (m : ℕ) : Equiv.Perm (Fin (m + m)) :=
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  e.symm.trans ((Equiv.sumComm _ _).trans e)

def polarity (i : Fin (m + m)) : ℂ :=
  Sum.elim (fun _ : Fin m ↦ (1 : ℂ)) (fun _ : Fin m ↦ (-1 : ℂ))
    (finSumFinEquiv.symm i)

theorem exchange_twice (i : Fin (m + m)) : exchange m (exchange m i) = i :=
  involutive_index_swap (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) i

theorem exchange_polarity (i : Fin (m + m)) : polarity (exchange m i) = -polarity i :=
  exchanged_sign (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)) i

theorem polarity_real (i : Fin (m + m)) : conj (polarity i) = polarity i := by
  unfold polarity
  cases (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm i <;> simp

theorem polarity_square (i : Fin (m + m)) : polarity i * polarity i = 1 := by
  unfold polarity
  cases (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m)).symm i <;> simp

/-- This signed conjugation fixes the image of the real quaternionic algebra. -/
def pairedStar (A : Mat (m + m)) : Mat (m + m) :=
  Matrix.of fun i j ↦ polarity i * polarity j * conj (A (exchange m i) (exchange m j))

theorem paired_add (A B : Mat (m + m)) : pairedStar (A + B) = pairedStar A + pairedStar B := by
  apply Matrix.ext
  intro i j
  simp [pairedStar, mul_add]

theorem paired_sub (A B : Mat (m + m)) : pairedStar (A - B) = pairedStar A - pairedStar B := by
  apply Matrix.ext
  intro i j
  simp [pairedStar, mul_sub]

theorem paired_smul (z : ℂ) (A : Mat (m + m)) :
    pairedStar (z • A) = conj z • pairedStar A := by
  apply Matrix.ext
  intro i j
  simp [pairedStar, mul_left_comm]

def singleEntry {n : ℕ} (i j : Fin n) : Mat n := Matrix.single i j 1

theorem paired_single (i j : Fin (m + m)) :
    pairedStar (singleEntry i j) =
      (polarity i * polarity j) • singleEntry (exchange m i) (exchange m j) := by
  exact Matrix.ext fun p q ↦
    twisted_matrix_unit (exchange m) exchange_twice polarity exchange_polarity i j p q

theorem joint_adjoint (i j : Fin (m + m)) :
    (symplecticEntry (exchange m) polarity singleEntry i j)ᴴ =
      symplecticEntry (exchange m) polarity singleEntry j i :=
  signed_unit_adjoint (exchange m) polarity polarity_real i j

theorem joint_pairing (i j : Fin (m + m)) :
    pairedStar (symplecticEntry (exchange m) polarity singleEntry i j) =
      -symplecticEntry (exchange m) polarity singleEntry j i := by
  have ha : polarity i * polarity j * (polarity i * polarity j) = 1 := by
    simpa only [mul_comm (polarity j) (polarity i)] using
      paired_sign_square polarity polarity_square i j
  have hr : conj (polarity i * polarity j) = polarity i * polarity j := by
    rw [map_mul, polarity_real, polarity_real]
  rw [symplecticEntry, paired_sub, paired_smul, paired_single, paired_single,
    exchange_twice, exchange_twice, exchange_polarity, exchange_polarity, neg_mul_neg,
    symplecticEntry, mul_comm (polarity j) (polarity i)]
  exact twisted_compact_unit _ _ _ ha hr

theorem compactP_real (i j : Fin (m + m)) :
    let A := compactP (exchange m) polarity singleEntry i j
    pairedStar A = A ∧ Aᴴ = -A :=
  ⟨fixed_difference pairedStar paired_sub _ _ (joint_pairing i j) (joint_pairing j i),
    skew_difference _ _ (joint_adjoint i j) (joint_adjoint j i)⟩

theorem compactQ_real (i j : Fin (m + m)) :
    let A := compactQ (exchange m) polarity singleEntry i j
    pairedStar A = A ∧ Aᴴ = -A :=
  ⟨fixed_imaginary_sum pairedStar paired_add paired_smul _ _ (joint_pairing i j)
      (joint_pairing j i),
    skew_imaginary_sum _ _ (joint_adjoint i j) (joint_adjoint j i)⟩

end BMSZ.Theory.Paper.JAMS.Minimal
