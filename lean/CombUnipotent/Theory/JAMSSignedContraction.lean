import CombUnipotent.Theory.JAMSPairedSums
import CombUnipotent.Theory.JAMSPairedSumsProofs
import CombUnipotent.Theory.JAMSPairedSumsIdentities
import CombUnipotent.Theory.JAMSCompactProducts
import CombUnipotent.Theory.JAMSCompactProductsProofs
import CombUnipotent.Theory.JAMSCompactProductsIdentities

/-! # Signed contractions of the shifted minor equations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

/-- Remove the half trace from the matrix generators. -/
def unshift (E : ι → ι → A) (i j : ι) :=
  E i j - if i = j then (1 / 2 : ℂ) • (1 : A) else 0

/-- The equations keep the correction from differentiating a coordinate. -/
def Minors (T : ι → ι → A) : Prop :=
  ∀ i j k l, T i j * T k l - T i l * T k j =
    (if j = k then T i l else 0) - (if l = k then T i j else 0)

variable (b : Equiv.Perm ι) (s : ι → ℂ)

def pairingTerm (E : ι → ι → A) (i j : ι) : A :=
  (s i * s j) • (E i j * E (b i) (b j))

theorem pair_rows (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (T : ι → ι → A) (hm : Minors T) (i j : ι) :
    pairingTerm b s T i j + pairingTerm b s T i (b j) =
      -(if j = b i then T i i else 0) - (if j = i then T i i else 0) := by
  unfold pairingTerm
  rw [paired_reversal b hb s hs T i j, ← sub_eq_add_neg, ← smul_sub,
    hm i j (b i) (b j)]
  exact signed_diagonal_correction b hb s hs hsq T i j

theorem paired_contraction (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (T : ι → ι → A) (hm : Minors T) :
    (∑ i, ∑ j, pairingTerm b s T i j) = -(∑ i, T i i) := by
  apply cancel_additive_double
  rw [← sum_pair_duplicate b (pairingTerm b s T)]
  simp_rw [pair_rows b s hb hs hsq T hm]
  rw [sum_negative_diagonals, sub_eq_add_neg]

theorem paired_diagonal_change (hsq : ∀ i, s i * s i = 1) (E : ι → ι → A) (i j : ι) :
    pairingTerm b s E i j - pairingTerm b s (unshift E) i j =
      if j = i then
        (1 / 2 : ℂ) • E i i + (1 / 2 : ℂ) • E (b i) (b i) - (1 / 4 : ℂ) • (1 : A)
      else 0 := by
  by_cases h : j = i
  · subst j
    simp only [pairingTerm, unshift, if_true, hsq, one_smul]
    exact diagonal_subtraction _ _
  · simp [pairingTerm, unshift, h, Ne.symm h]

theorem contraction_change (hsq : ∀ i, s i * s i = 1) (E : ι → ι → A)
    (h : ∑ i, E i i = 0) :
    (∑ i, ∑ j, pairingTerm b s E i j) - (∑ i, ∑ j, pairingTerm b s (unshift E) i j) =
      (-(Fintype.card ι : ℂ) / 4) • (1 : A) := by
  simp_rw [← Finset.sum_sub_distrib, paired_diagonal_change b s hsq E,
    Finset.sum_ite_eq' Finset.univ, Finset.mem_univ, if_true]
  exact diagonal_sum_correction (fun i ↦ E i i) (fun i ↦ E (b i) (b i))
    h (paired_diagonal_sum E b h)

theorem signed_contraction (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (E : ι → ι → A) (h : ∑ i, E i i = 0)
    (hm : Minors (unshift E)) :
    (∑ i, ∑ j, pairingTerm b s E i j) = ((Fintype.card ι : ℂ) / 4) • (1 : A) := by
  have ht : (∑ i, unshift E i i) = (-(Fintype.card ι : ℂ) / 2) • (1 : A) := by
    simp only [unshift, if_true]
    exact shifted_trace_sum (fun i ↦ E i i) h
  have hc := contraction_change b s hsq E h
  rw [paired_contraction b s hb hs hsq _ hm, ht] at hc
  exact contracted_shift_value _ hc

end BMSZ.Theory.Paper.JAMS.Minimal
