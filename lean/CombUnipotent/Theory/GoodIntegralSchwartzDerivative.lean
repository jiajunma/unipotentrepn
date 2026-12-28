import CombUnipotent.Theory.GoodIntegralSchwartzWord

/-! # Scalar derivatives from the uniform Schwartz bounds -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {r : G → ℝ} {f : G → ℂ} {d : ℝ → G}

def point (g : G) (k : K) : (G →ᵇ C(K,ℂ)) →L[ℝ] ℂ :=
  (ContinuousMap.evalCLM ℝ k).comp (BoundedContinuousFunction.evalCLM ℝ g)

omit [Group G] in
theorem point_deriv {v : ℝ × E → G →ᵇ C(K,ℂ)} (hv : ContDiff ℝ ∞ v)
    (x : E) (g : G) (k : K) :
    HasDerivAt (fun t ↦ v (t,x) g k) (fderiv ℝ v (0,x) (1,0) g k) 0 := by
  have eh : HasDerivAt (fun t : ℝ ↦ (t,x)) (1,0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
  exact (point g k).hasFDerivAt.comp_hasDerivAt _
    (((hv.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt _ eh)

/-- Directional derivative of a left translate at zero. -/
def first (d : ℝ → G) (f : G → ℂ) (g : G) :=
  deriv (fun t ↦ f (d t * g)) 0

theorem Rapid.derivative (h : Rapid r f) (hd : Direction d) (g : G) :
    HasDerivAt (fun t ↦ f (d t * g)) (first d f g) 0 := by
  obtain ⟨v,hv,he⟩ := h (ℝ × ℝ) Unit _ (Word.line d hd (ContinuousLinearMap.fst ℝ ℝ ℝ)) 0
  have a := point_deriv hv 0 g ()
  simp only [he,pow_zero,one_mul] at a
  exact a.differentiableAt.hasDerivAt

theorem Rapid.derivative_at (h : Rapid r f) (hd : Direction d) (g : G) (t : ℝ) :
    HasDerivAt (fun s ↦ f (d s * g)) (first d f (d t * g)) t := by
  have a := h.derivative hd (d t * g)
  simp only [← mul_assoc,← hd.add] at a
  rw [← sub_self t] at a
  simpa only [sub_add_cancel] using a.comp_sub_const t t

theorem Rapid.first (h : Rapid r f) (hd : Direction d) :
    Rapid r (first d f) := by
  intro E _ _ _ K _ _ u hu n
  have hi : Word (fun (z : ℝ × E) k ↦ d z.1 * u z.2 k) :=
    (Word.line d hd (ContinuousLinearMap.fst ℝ ℝ E)).mul
      (hu.change (ContinuousLinearMap.snd ℝ ℝ E) continuous_id)
  obtain ⟨v,hv,he⟩ := h _ K _ hi n
  refine ⟨fun x ↦ fderiv ℝ v (0,x) (1,0),?_,fun x g k ↦ ?_⟩
  · have hc : ContDiff ℝ ∞ (fun x : E ↦ fderiv ℝ v (0,x)) :=
      (hv.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id)
    exact hc.clm_apply contDiff_const
  · have a := point_deriv hv x g k
    simp only [he,mul_assoc] at a
    exact a.unique ((h.derivative hd _).const_mul _)

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
