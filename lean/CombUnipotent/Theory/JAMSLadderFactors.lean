import CombUnipotent.Theory.JAMSSuccessiveForm

/-! # The weight polynomial and positivity of the divided sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem ladder_factor_cast (p q k : ℕ) :
    (ladderFactor p q k : ℂ) = ((ladderWeight p q k : ℂ) - (p : ℂ) / 2) * ((ladderWeight p q k :
      ℂ) - (q : ℂ) / 2) := by
  unfold ladderFactor
  push_cast
  rfl

theorem ladder_factor_difference (p q k : ℕ) :
    ladderFactor p q (k + 1) - ladderFactor p q k = 2 * ladderWeight p q k + 1 - ((p : ℝ) + q) /
      2 := by
  unfold ladderFactor ladderWeight
  push_cast
  ring

theorem ladder_factor_zero (p q : ℕ) :
    ladderFactor p q 0 = 0 := by
  by_cases h : p ≤ q
  · simp [ladderFactor, ladderWeight, max_eq_right h]
  · simp [ladderFactor, ladderWeight, max_eq_left (le_of_not_ge h)]

theorem ladder_form_succ {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) (k : ℕ) (x y : V) :
    ladderForm F B (k + 1) x y = (ladderFactor p q (k + 1) : ℂ)⁻¹ * (∑ i, ∑ j, ladderForm F B k
      (F i j x) (F i j y)) := by
  rw [ladderForm]
  simp only [lowerForm, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]

theorem ladder_form_zero {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) :
    ladderForm F B 0 = B := by rfl

theorem ladder_weight_succ (p q k : ℕ) :
    ladderWeight p q (k + 1) = ladderWeight p q k + 1 := by
  unfold ladderWeight
  rw [Nat.cast_add, Nat.cast_one, add_assoc]

theorem ladder_weight_zero (p q : ℕ) :
    ladderWeight p q 0 = ((max p q : ℕ) : ℝ) / 2 := by
  simp only [ladderWeight, Nat.cast_zero, add_zero]

theorem lower_form_apply {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin q →
    Module.End ℂ V) (B : Positive.Form V) (x y : V) :
    lowerForm F B x y = ∑ i, ∑ j, B (F i j x) (F i j y) := by simp only [lowerForm, LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]

theorem lower_form_nonnegative {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (F : Fin p → Fin
    q → Module.End ℂ V) (B : Positive.Form V) (hB : ∀ x, Positive.Nonnegative (B x x)) (x : V) :
    Positive.Nonnegative (lowerForm F B x x) := by
  simp only [lowerForm, LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply, Positive.Nonnegative, Complex.re_sum, Complex.im_sum]
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact (hB _).1
  · apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    exact (hB _).2

theorem normalized_form_continuous {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (B
    : Positive.Form V) (c : ℝ) (hB : Continuous (fun z : V × V ↦ B z.1 z.2)) :
    Continuous (fun z : V × V ↦ ((c : ℂ)⁻¹ • B) z.1 z.2) := by
  change Continuous (fun z : V × V ↦ ((c : ℂ)⁻¹) * B z.1 z.2)
  exact continuous_const.mul hB

theorem ladder_factor_pos (p q k : ℕ) :
    0 < ladderFactor p q (k + 1) := by
  have hp : (p : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast le_max_left p q
  have hq : (q : ℝ) ≤ ((max p q : ℕ) : ℝ) := by
    exact_mod_cast le_max_right p q
  have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  unfold ladderFactor ladderWeight
  apply mul_pos <;> linarith

theorem lower_form_continuous {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace
    V] (F : Fin p → Fin q → Module.End ℂ V) (B : Positive.Form V) (hF : ∀ i j, Continuous (F i j))
    (hB : Continuous (fun z : V × V ↦ B z.1 z.2)) :
    Continuous (fun z : V × V ↦ lowerForm F B z.1 z.2) := by
  simp only [lowerForm, LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine continuous_finsetSum _ (fun j _ => ?_)
  exact hB.comp (((hF i j).comp continuous_fst).prodMk ((hF i j).comp continuous_snd))

theorem normalized_form_nonnegative {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V)
    {c : ℝ} (hc : 0 < c) (hp : ∀ x, Positive.Nonnegative (B x x)) (x : V) :
    Positive.Nonnegative (((c : ℂ)⁻¹ • B) x x) := by
  change Positive.Nonnegative ((c : ℂ)⁻¹ * B x x)
  rw [← Complex.ofReal_inv]
  have h := hp x
  unfold Positive.Nonnegative at h ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, h.2, mul_zero]
  exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) h.1, True.intro⟩

end BMSZ.Theory.Paper.JAMS.Minimal
