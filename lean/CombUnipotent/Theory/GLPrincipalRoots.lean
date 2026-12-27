import CombUnipotent.Theory.GLPrincipalBlocks

/-! # From positive roots to the half-integral strings of Counting -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (standard block signDet Piece realCharacter line)
open GoodUnitary (Slots)
open Matrix TypeA Orbit Counting.BlockSigns

variable {b : DualPart} {hb : b.SortedGE}

variable {n : ℕ}

/-- Product of the absolute positive roots of a single real block. -/
def rootProduct (d : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then |d i / d j| else 1

theorem root_product (d : Fin n → ℝ) :
    rootProduct d = ∏ i, |d i| ^ (n - 1 - i.val) / |d i| ^ i.val := by
  let f (i j : Fin n) := if i < j then |d i| else 1
  let g (i j : Fin n) := if i < j then |d j| else 1
  have h : rootProduct d = ∏ i, ∏ j, f i j / g i j := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    unfold f g
    split <;> simp [abs_div]
  rw [h]
  simp only [Finset.prod_div_distrib]
  rw [Finset.prod_comm (f := g)]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    unfold f
    rw [← Finset.prod_filter,Finset.prod_const]
    have hs : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
    rw [hs,Fin.card_Ioi]
  · apply Finset.prod_congr rfl
    intro j _
    unfold g
    rw [← Finset.prod_filter,Finset.prod_const]
    have hs : Finset.univ.filter (fun i ↦ i < j) = Finset.Iio j := by ext; simp
    rw [hs,Fin.card_Iio]

private theorem ratio (i : Fin n) {x : ℝ} (hx : x ≠ 0) :
    |x| ^ (n - 1 - i.val) / |x| ^ i.val = |x| ^ (weight n i.val : ℝ) := by
  have he : (weight n i.val : ℝ) =
      ((n - 1 - i.val : ℕ) : ℝ) - (i.val : ℝ) := by
    have hi : weight n i.val = ((n - 1 - i.val : ℕ) : ℤ) - (i.val : ℤ) := by
      unfold weight
      omega
    rw [hi]
    push_cast
    rfl
  rw [he,Real.rpow_sub (abs_pos.mpr hx),Real.rpow_natCast,Real.rpow_natCast]

/-- The square root of the Borel modulus on a real block has exponents
$(n-1)/2,(n-3)/2,\ldots,(1-n)/2$. -/
theorem root_sqrt (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    Real.sqrt (rootProduct d) = ∏ i, |d i| ^ ((weight n i.val : ℝ) / 2) := by
  rw [root_product]
  simp_rw [fun i ↦ ratio i (hd i)]
  rw [Real.sqrt_prod _ (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _),mul_one_div]

/-- Modulus from the standard Jacobian formula on the product Borel. -/
def modulus (g : upper b) : ℝ :=
  ∏ j : Fin b.length, rootProduct (fun i : Piece b j ↦ diagonal g ⟨j,i⟩)

/-- All blocks at once, with no restriction on repeated or empty strings. -/
theorem modulus_sqrt (g : upper b) :
    Real.sqrt (modulus g) =
      ∏ i : Slots b, |diagonal g i| ^ ((weight (b.get i.1) i.2.val : ℝ) / 2) := by
  unfold modulus
  rw [Real.sqrt_prod,Fintype.prod_sigma]
  · apply Finset.prod_congr rfl
    intro j _
    exact root_sqrt _ (fun i ↦ diagonal_ne g ⟨j,i⟩)
  · intro j _
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro l _
    split <;> positivity

end BMSZ.Theory.GLPrincipal
