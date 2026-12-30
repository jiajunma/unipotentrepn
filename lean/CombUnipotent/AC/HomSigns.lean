import CombUnipotent.Classical.Models
import CombUnipotent.Howe.JointCCR

/-!
# Creation and differentiation on a unitary rectangle

Keep the original positions in the Heisenberg space. On an unequal
pair of signs change the polarization by the quarter turn (f, −e).
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Complex (I)
open scoped Classical

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E} (b : Darboux H ι)

open ClassicalSpace in
/-- A concrete symplectic carrier for any finite set of matrix entries. -/
def coordinatePair (ι : Type) [Fintype ι] :
    Darboux (symplectic (Fintype.card ι)) ι where
  skew := rfl
  e i := (0, Pi.single (Fintype.equivFin ι i) 1)
  f i := (Pi.single (Fintype.equivFin ι i) (2*I)⁻¹, 0)
  ee i j := by
    change (0 : Coord _) ⬝ᵥ _ - _ ⬝ᵥ (0 : Coord _) = 0
    rw [zero_dotProduct,dotProduct_zero,sub_zero]
  ff i j := by
    change _ ⬝ᵥ (0 : Coord _) - (0 : Coord _) ⬝ᵥ _ = 0
    rw [dotProduct_zero,zero_dotProduct,sub_zero]
  fe i j := by
    change 2*I * ((Pi.single _ _ : Coord _) ⬝ᵥ (Pi.single _ _ : Coord _) -
      (0 : Coord _) ⬝ᵥ (0 : Coord _)) = _
    rw [single_dotProduct,zero_dotProduct,sub_zero,Pi.single_apply]
    by_cases h : i = j
    · subst j
      simp
      rw [← mul_assoc, mul_assoc (2:ℂ), Complex.I_mul_I]
      norm_num
    · simp [h]
  dim := by
    rw [finrank_prod,finrank_pi, Fintype.card_fin,two_mul]

theorem off_axis {i j : ι} (h : i ≠ j) :
    H.B (b.f i) (b.e j) = 0 ∧ H.B (b.e i) (b.f j) = 0 := by
  have hf (s t : ι) (hne : s ≠ t) : H.B (b.f s) (b.e t) = 0 := by
    have ht := b.fe s t
    rw [ite_eq_right hne] at ht
    exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨hf i j h, ?_⟩
  rw [H.B_swap, hf j i h.symm, mul_zero]

/-- A true value denotes two equal signs. -/
def polarize (σ : ι → Bool) : Darboux H ι where
  skew := b.skew
  e i := if σ i then b.e i else b.f i
  f i := if σ i then b.f i else -b.e i
  ee i j := by
    by_cases h : i = j
    · subst j
      split <;> first | apply b.ee | apply b.ff
    obtain ⟨a,c⟩ := off_axis b h
    split_ifs <;> first | apply b.ee | apply b.ff | exact a | exact c
  ff i j := by
    by_cases h : i = j
    · subst j
      split <;> simp only [map_neg,LinearMap.neg_apply,b.ee,b.ff,neg_zero]
    obtain ⟨a,c⟩ := off_axis b h
    split_ifs <;> simp only [map_neg,LinearMap.neg_apply,b.ee,b.ff,a,c,neg_zero]
  fe i j := by
    by_cases h : i = j
    · subst j
      split
      · exact b.fe i i
      · rw [map_neg,LinearMap.neg_apply,H.B_swap,b.skew,neg_one_mul,neg_neg,b.fe]
    obtain ⟨a,c⟩ := off_axis b h
    rw [ite_eq_right h]
    split_ifs <;> simp only [map_neg,LinearMap.neg_apply,b.ee,b.ff,a,c,neg_zero,mul_zero]
  dim := b.dim

theorem signed_letters (σ : ι → Bool) (i : ι) (p : Poly ι) :
    letters (polarize b σ) (b.e i) p =
      (if σ i then X i * p else -pderiv i p) ∧
    letters (polarize b σ) (b.f i) p =
      (if σ i then pderiv i p else X i * p) := by
  have he := letters_e (polarize b σ) i p
  have hf := letters_f (polarize b σ) i p
  by_cases h : σ i = true
  · rw [ite_eq_left h,ite_eq_left h]
    exact ⟨by simpa only [polarize,ite_eq_left h] using he,
      by simpa only [polarize,ite_eq_left h] using hf⟩
  rw [ite_eq_right h,ite_eq_right h]
  refine ⟨?_, by simpa only [polarize,ite_eq_right h] using he⟩
  apply neg_injective
  rw [neg_neg]
  simpa only [polarize,ite_eq_right h,map_neg,LinearMap.neg_apply] using hf

/-- The two signature bases in the Hom realization. -/
def sameSign {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (r : Fin N × Fin n) :=
  decide (s r.1 = t r.2)

end BMSZ.AC.TypeA
