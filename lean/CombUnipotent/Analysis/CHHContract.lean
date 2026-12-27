import CombUnipotent.Analysis.CHHContractShift

/-!
# Contraction on the regular test functions

The test against a proposed image determines its energy. Evaluating the
positive shifted form on e f - a proves the bound before construction of
any ambient Hilbert space operator.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Contract

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {D : Set G} [CompactSpace D] {r : ℕ}

theorem contract (L : DualTest D r) (hs : Hermitian L)
    (hL : ∀ (f : Fin r → G → ℂ) (hf : Good f), (L (regular D dg hf hf)).re ≤ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ (f a : Fin r → G → ℂ) (hf : Good f) (_ha : Good a),
      (∀ (w : Fin r → G → ℂ) (hw : Good w),
        (∑ i, regCoeff dg (w i) (a i) 1) =
          L (regular D dg hw hf) + (e : ℂ) * (∑ i, regCoeff dg (w i) (f i) 1)) →
      (∑ i, energy dg (a i)) ≤ e^2 * ∑ i, energy dg (f i) := by
  let e : ℝ := 1 + ‖L‖
  have he : 0 < e := by unfold e; positivity
  have hn {w : Fin r → G → ℂ} (hw : Good w) : 0 ≤ shift dg L e hw hw := by
    have h₀ : 0 ≤ ∑ i, energy dg (w i) := Finset.sum_nonneg fun _ _ ↦ energy_nonneg _ _
    have h₁ := (abs_le.mp (regular_test_bound dg L hw)).1
    rw [shift_diag]
    unfold e
    linarith
  have hu {w : Fin r → G → ℂ} (hw : Good w) :
      shift dg L e hw hw ≤ e * ∑ i, energy dg (w i) := by
    rw [shift_diag]
    exact add_le_of_nonpos_left (hL w hw)
  refine ⟨e,he,?_⟩
  intro f a hf ha h
  have hx : shift dg L e ha hf = ∑ i, energy dg (a i) := by
    rw [shift,← h a ha]
    simp only [← energy_eq_regCoeff,← Complex.ofReal_sum,Complex.ofReal_re]
  have hz := hn (good_sub e hf ha)
  rw [shift_sub dg L e hf ha,shift_symm dg L hs e hf (good_sub e hf ha),
    shift_symm dg L hs e ha (good_sub e hf ha),
    shift_sub dg L e hf ha hf,shift_sub dg L e hf ha ha,
    shift_symm dg L hs e hf ha,hx] at hz
  apply le_of_mul_le_mul_left _ he
  linarith only [hz,hu ha,mul_le_mul_of_nonneg_left (hu hf) (sq_nonneg e)]

end BMSZ.Analysis.Positive.CHH
