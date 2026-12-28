import CombUnipotent.Theory.GoodDoubleMomentTensor

/-! # Complex integration and absolute moments under one majorant -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis MeasureTheory
open scoped Classical

variable {E V L : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [MeasurableSpace L] {ν : Measure L} {K : L → Pairing E V} {t f : L → ℝ}

structure Weighted (ν : Measure L) (t : L → ℝ) (K : L → Pairing E V) where
  estimate : GoodAbsolute.Estimate ν t 1 K
  complex : ∀ x y, Integrable (fun i ↦ (Real.exp (t i) : ℂ) * K i x y) ν
  cont : Continuous fun z : E × V ↦ ∫ i, (Real.exp (t i) : ℂ) * K i z.1 z.2 ∂ν

theorem weighted [IsTopologicalAddGroup E] [IsTopologicalAddGroup V]
    {p : Seminorm ℂ E} {q : Seminorm ℂ V} (hp : Continuous p)
    (hq : Continuous q) (ht : Measurable t) (hf : Integrable f ν)
    (hm : ∀ x y, AEStronglyMeasurable (fun i ↦ K i x y) ν)
    (h : ∀ i x y, Real.exp (t i) * ‖K i x y‖ ≤ f i * p x * q y) :
    Nonempty (Weighted ν t K) := by
  let W := fun i ↦ (Real.exp (t i) : ℂ) • K i
  have eq (i x y) : ‖W i x y‖ = Real.exp (t i) * ‖K i x y‖ := by
    change ‖(Real.exp (t i) : ℂ) * K i x y‖ = _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : Measurable fun i ↦ (Real.exp (t i) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.measurable_exp.comp ht)
  obtain ⟨U,hu,hh⟩ := integrate_dominated W hp hq hf
    (fun i x y ↦ (eq i x y).trans_le (h i x y))
    (fun x y ↦ hw.aestronglyMeasurable.mul (hm x y))
  refine ⟨⟨⟨p,q,max 1 (∫ i, f i ∂ν),hp,hq,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ?_,?_⟩,fun x y ↦ (hh x y).1,?_⟩⟩
  · intro x y
    simpa only [one_mul,eq] using (hh x y).1.norm
  · intro x y
    have hb := (hh x y).2.1
    simp only [eq] at hb
    simp only [one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg _ _)) (apply_nonneg _ _))
  · apply hu.congr
    exact fun z ↦ (hh z.1 z.2).2.2

end BMSZ.Theory.GoodDoubleMoment
