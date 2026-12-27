import CombUnipotent.Analysis.SphericalUpperData

/-! # Product volume under triangular changes of an arbitrary number of root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.Triangular
open MeasureTheory MeasureTheory.Measure Real
open scoped ENNReal

variable {n : ℕ}

def join (x : ℝ) (y : Coord n) : Coord (n+1) := Fin.cons x y

theorem join_preserving :
    MeasurePreserving (fun p : ℝ × Coord n ↦ join p.1 p.2) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
  have h : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have he : (fun p : ℝ × Coord n ↦ join p.1 p.2) = e.symm := by
    ext p i
    change Fin.cons (α := fun _ : Fin (n+1) ↦ ℝ) p.1 p.2 i =
      Fin.insertNth (α := fun _ : Fin (n+1) ↦ ℝ) 0 p.1 p.2 i
    simp only [Fin.insertNth_zero,cast_eq]
  rw [he]
  exact h.symm e

theorem split (f : Coord (n+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ u : ℝ, ∫⁻ v : Coord n, f (join u v) := by
  rw [← join_preserving.lintegral_comp hf]
  exact lintegral_prod (μ := volume) (ν := volume) _ (hf.comp join_preserving.measurable).aemeasurable

/-- The increment in a coordinate depends only on strictly earlier coordinates. -/
def Translates (f : Coord n → Coord n) : Prop :=
  ∀ (i : Fin n) (x y : Coord n), (∀ j, j < i → x j = y j) →
    f x i - x i = f y i - y i

def rest (f : Coord (n+1) → Coord (n+1)) (x : ℝ) (y : Coord n) : Coord n :=
  fun i ↦ f (join x y) i.succ

theorem Translates.rest {f : Coord (n+1) → Coord (n+1)} (h : Translates f) (x : ℝ) :
    Translates (Triangular.rest f x) := by
  intro i y z he
  have e : ∀ j, j < i.succ → join x y j = join x z j := by
    intro j hj
    cases j using Fin.cases with
    | zero => simp [join]
    | succ j => simpa only [join,Fin.cons_succ] using he j (Fin.succ_lt_succ_iff.mp hj)
  simpa only [Triangular.rest,join,Fin.cons_succ] using h _ _ _ e

theorem Translates.decompose {f : Coord (n+1) → Coord (n+1)} (h : Translates f)
    (x : ℝ) (y : Coord n) :
    f (join x y) = join (x + f 0 0) (Triangular.rest f x y) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    have e := h 0 (join x y) 0 (fun _ h ↦ False.elim (Fin.not_lt_zero _ h))
    simp only [join,Fin.cons_zero,Pi.zero_apply,sub_zero] at *
    linarith
  | succ i => simp only [join,Fin.cons_succ,Triangular.rest]

theorem Translates.integral {f : Coord n → Coord n} (h : Translates f) (hm : Measurable f)
    (g : Coord n → ℝ≥0∞) (hg : Measurable g) : (∫⁻ x, g (f x)) = ∫⁻ x, g x := by
  induction n with
  | zero =>
    exact lintegral_congr fun x ↦ congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    rw [split _ (show Measurable fun x ↦ g (f x) from hg.comp hm),split g hg]
    rw [← lintegral_add_right_eq_self (fun x ↦ ∫⁻ y : Coord n, g (join x y)) (f 0 0)]
    refine lintegral_congr fun x ↦ ?_
    simp_rw [h.decompose]
    have hj (u : ℝ) : Measurable (join (n := n) u) :=
      join_preserving.measurable.comp (measurable_const.prodMk measurable_id')
    have hh : Measurable (Triangular.rest f x) := measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i.succ).comp (hm.comp (hj x))
    exact ih (h.rest x) hh (fun y ↦ g (join (x+f 0 0) y)) (hg.comp (hj _))

theorem Translates.volume {f : Coord n → Coord n} (h : Translates f) (hm : Measurable f) :
    MeasurePreserving f := by
  refine ⟨hm,?_⟩
  ext S hs
  let g : Coord n → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hs
  have he (μ : Measure (Coord n)) : μ S = ∫⁻ x, g x ∂μ := by
    rw [show g = _ from rfl,lintegral_indicator hs,setLIntegral_const,one_mul]
  rw [he,he MeasureTheory.volume,lintegral_map hg hm,h.integral hm g hg]

/-- Triangular logarithmic diagonal. In particular the equalities are purely
algebraic and require no differentiability. -/
def Scales (w : Coord n) (f : Coord n → Coord n) : Prop :=
  ∀ (i : Fin n) (x y : Coord n), (∀ j, j < i → x j = y j) →
    f x i - f y i = exp (-w i) * (x i - y i)

theorem Scales.map {f : Coord n → Coord n} {w : Coord n} (h : Scales w f)
    (hm : Measurable f) :
    Measure.map f volume = ENNReal.ofReal (exp (∑ i, w i)) • volume := by
  let g : Coord n → Coord n := fun x i ↦ exp (w i) * f x i
  have hg : Measurable g := measurable_pi_iff.mpr fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp hm)
  have ht : Translates g := by
    intro i x y he
    have e := congrArg (exp (w i) * ·) (h i x y he)
    rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul,mul_sub] at e
    simp only [g]
    linarith
  have he : f = dilate w ∘ g := by
    ext x i
    simp only [Function.comp_apply,g,dilate,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  have hd : Measurable (dilate w) := by unfold dilate; fun_prop
  rw [he,← Measure.map_map hd hg,(ht.volume hg).map_eq,Heisenberg.dilate_volume]

end BMSZ.Analysis.Positive.Triangular
