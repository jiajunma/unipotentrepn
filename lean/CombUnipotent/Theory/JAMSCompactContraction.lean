import CombUnipotent.Theory.JAMSSignedContraction

/-! # The sum of the two compact squares in the given algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

variable {ι A : Type} [Ring A] [Algebra ℂ A] (b : Equiv.Perm ι) (s : ι → ℂ)
  (E : ι → ι → A)

def symplecticEntry (i j : ι) : A := E i j - (s i * s j) • E (b j) (b i)

def compactP (i j : ι) : A := symplecticEntry b s E i j - symplecticEntry b s E j i

def compactQ (i j : ι) : A :=
  Complex.I • (symplecticEntry b s E i j + symplecticEntry b s E j i)

def contractionTerm (i j : ι) : A := E i j * E j i - pairingTerm b s E i j

def symplecticProduct (i j : ι) : A :=
  symplecticEntry b s E i j * symplecticEntry b s E j i

theorem symplectic_expansion (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (i j : ι) :
    symplecticProduct b s E i j = contractionTerm b s E i j + contractionTerm b s E (b j) (b i) := by
  have ha : (s i * s j) * (s i * s j) = 1 := by
    simpa only [mul_comm (s j) (s i)] using paired_sign_square s hsq i j
  unfold symplecticProduct symplecticEntry contractionTerm pairingTerm
  rw [hb, hb, hs, hs, neg_mul_neg, mul_comm (s j) (s i)]
  exact paired_compact_product _ _ _ _ _ ha

variable [Fintype ι] [DecidableEq ι]

theorem contraction_total (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (h : ∑ i, E i i = 0) (hm : Minors (unshift E))
    {c : ℂ} (hc : (∑ i, ∑ j, E i j * E j i) = c • (1 : A)) :
    (∑ i, ∑ j, contractionTerm b s E i j) = c • (1 : A) - ((Fintype.card ι : ℂ) / 4) • (1 : A) := by
  simp only [contractionTerm, Finset.sum_sub_distrib, hc, signed_contraction b s hb hs hsq E h hm]

/-- This identity uses only the explicit shifted minors, trace and Casimir equations. -/
theorem compact_square_sum (hb : ∀ i, b (b i) = i) (hs : ∀ i, s (b i) = -s i)
    (hsq : ∀ i, s i * s i = 1) (h : ∑ i, E i i = 0) (hm : Minors (unshift E))
    {c : ℂ} (hc : (∑ i, ∑ j, E i j * E j i) = c • (1 : A)) :
    (∑ i, ∑ j, (compactP b s E i j * compactP b s E i j +
      compactQ b s E i j * compactQ b s E i j)) =
        (2 * (Fintype.card ι : ℂ) - 8 * c) • (1 : A) := by
  have hp (i j : ι) : compactP b s E i j * compactP b s E i j +
      compactQ b s E i j * compactQ b s E i j =
      (-2 : ℂ) • (symplecticProduct b s E i j + symplecticProduct b s E j i) :=
    compact_two_squares _ _
  simp_rw [hp, ← Finset.smul_sum]
  rw [sum_swap_duplicate]
  apply contracted_square_value
  simp_rw [symplectic_expansion b s E hb hs hsq]
  rw [sum_reverse_duplicate, contraction_total b s E hb hs hsq h hm hc]

end BMSZ.Theory.Paper.JAMS.Minimal
