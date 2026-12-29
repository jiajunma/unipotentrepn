import CombUnipotent.Analysis.OpenCellClosureTensorDeriv
import CombUnipotent.Analysis.OpenCellCompactExtensionWord
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Joint smoothness in products of one-parameter subgroups

Scalar smoothness of individual orbits supplies a continuous generator
for each flow. In products, differentiating a factor inserts its generator
at precisely that position. We work with arbitrary finite dimensional
parameter spaces, without a norm on the representation space.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Closure
open Filter
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

structure Flow (T : ℝ → F →L[ℂ] F) : Prop where
  joint : Continuous (fun z : ℝ × F ↦ T z.1 z.2)
  generator : ∃ D : F →L[ℂ] F, ∀ t v (L : F →L[ℂ] ℂ),
    HasDerivAt (fun s ↦ L (T s v)) (L (T t (D v))) t

/-- The family closed under the terms in the product rule. -/
inductive Generated : (E → F) → Prop
  | const (u : F) : Generated (fun _ ↦ u)
  | map {u : E → F} (h : Generated u) (A : F →L[ℂ] F) : Generated (fun x ↦ A (u x))
  | add {u v : E → F} (h : Generated u) (k : Generated v) : Generated (fun x ↦ u x + v x)
  | smul {u : E → F} (h : Generated u) {c : E → ℂ} (hc : ContDiff ℝ ∞ c) :
    Generated (fun x ↦ c x • u x)
  | act {u : E → F} (h : Generated u) {T : ℝ → F →L[ℂ] F} (hT : Flow T)
      {p : E → ℝ} (hp : ContDiff ℝ ∞ p) : Generated (fun x ↦ T (p x) (u x))

namespace Generated

variable [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] {u v : E → F}

theorem continuous (h : Generated u) : Continuous u := by
  induction h with
  | const => exact continuous_const
  | map _ A ih => exact A.continuous.comp ih
  | add _ _ ih ik => exact ih.add ik
  | smul _ hc ih => exact hc.continuous.smul ih
  | act _ hT hp ih => exact hT.joint.comp (hp.continuous.prodMk ih)

/-- Every fixed directional derivative is represented simultaneously
on the whole dual, by another member of the family. -/
structure First (u : E → F) : Prop where
  diff : ∀ L : F →L[ℂ] ℂ, Differentiable ℝ (fun x ↦ L (u x))
  dir : ∀ y, ∃ w : E → F, Generated w ∧ ∀ (L : F →L[ℂ] ℂ) (x : E),
    fderiv ℝ (fun a ↦ L (u a)) x y = L (w x)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] in
theorem First.const (u : F) : First (fun _ : E ↦ u) where
  diff _ := differentiable_const _
  dir _ := ⟨_,.const 0,by simp⟩

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] in
theorem First.map (h : First u) (A : F →L[ℂ] F) : First (fun x ↦ A (u x)) where
  diff L := h.diff (L.comp A)
  dir y := by
    obtain ⟨w,hw,he⟩ := h.dir y
    exact ⟨_,hw.map A,fun L ↦ he (L.comp A)⟩

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] in
theorem First.add (h : First u) (k : First v) : First (fun x ↦ u x + v x) where
  diff L := by simp_rw [map_add]; exact (h.diff L).add (k.diff L)
  dir y := by
    obtain ⟨w,hw,he⟩ := h.dir y
    obtain ⟨z,hz,hf⟩ := k.dir y
    refine ⟨_,hw.add hz,fun L x ↦ ?_⟩
    simp_rw [map_add]
    change fderiv ℝ ((fun x ↦ L (u x)) + fun x ↦ L (v x)) x y = _
    rw [((h.diff L x).hasFDerivAt.add (k.diff L x).hasFDerivAt).fderiv]
    exact congrArg₂ (· + ·) (he L x) (hf L x)

omit [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] in
theorem First.smul (h : First u) (hu : Generated u)
    {c : E → ℂ} (hc : ContDiff ℝ ∞ c) : First (fun x ↦ c x • u x) where
  diff L := by
    simp_rw [map_smul]
    exact (hc.differentiable (by simp)).smul (h.diff L)
  dir y := by
    obtain ⟨w,hw,he⟩ := h.dir y
    have hd : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ c x y) :=
      (hc.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
    refine ⟨_,(hw.smul hc).add (hu.smul hd),fun L x ↦ ?_⟩
    simp_rw [map_add,map_smul]
    change fderiv ℝ (c • fun x ↦ L (u x)) x y = _
    rw [(((hc.differentiable (by simp)) x).hasFDerivAt.smul (h.diff L x).hasFDerivAt).fderiv]
    exact congrArg (fun z ↦ c x • z + fderiv ℝ c x y • L (u x)) (he L x)

variable [FiniteDimensional ℝ E]

theorem partials (h : First u) (hu : Generated u)
    {T : ℝ → F →L[ℂ] F} (hT : Flow T) {D : F →L[ℂ] F}
    (hD : ∀ t v (L : F →L[ℂ] ℂ), HasDerivAt (fun s ↦ L (T s v)) (L (T t (D v))) t)
    (L : F →L[ℂ] ℂ) (z : ℝ × E) :
    HasFDerivAt (fun w : ℝ × E ↦ L (T w.1 (u w.2)))
      ((ContinuousLinearMap.toSpanSingleton ℝ (L (T z.1 (D (u z.2))))).coprod
        (fderiv ℝ (fun a ↦ L (T z.1 (u a))) z.2)) z := by
  refine (hasStrictFDerivAt_uncurry_coprod
    (f := fun t x ↦ L (T t (u x)))
    (f₁ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (L (T t (D (u x)))))
    (f₂ := fun t x ↦ fderiv ℝ (fun a ↦ L (T t (u a))) x)
    (Eventually.of_forall fun w ↦ (hD w.1 (u w.2) L).hasFDerivAt)
    (Eventually.of_forall fun w ↦ (h.diff (L.comp (T w.1)) w.2).hasFDerivAt)
    ?_ ?_).hasFDerivAt
  · apply Continuous.continuousAt
    apply continuous_clm_apply.mpr
    intro r
    exact (L.continuous.comp (hT.joint.comp (continuous_fst.prodMk
      (D.continuous.comp (hu.continuous.comp continuous_snd))))).const_smul r
  · apply Continuous.continuousAt
    apply continuous_clm_apply.mpr
    intro y
    obtain ⟨w,hw,he⟩ := h.dir y
    exact (L.continuous.comp (hT.joint.comp (continuous_fst.prodMk
      (hw.continuous.comp continuous_snd)))).congr (fun p ↦ (he (L.comp (T p.1)) p.2).symm)

theorem First.act (h : First u) (hu : Generated u) {T : ℝ → F →L[ℂ] F}
    (hT : Flow T) {p : E → ℝ} (hp : ContDiff ℝ ∞ p) :
    First (fun x ↦ T (p x) (u x)) := by
  obtain ⟨D,hD⟩ := hT.generator
  have hh (L : F →L[ℂ] ℂ) (x : E) := (partials h hu hT hD L (p x,x)).comp (f := fun a ↦ (p a,id a)) x
    (((hp.differentiable (by simp)) x).hasFDerivAt.prodMk (hasFDerivAt_id x))
  refine ⟨fun L x ↦ (hh L x).differentiableAt,fun y ↦ ?_⟩
  obtain ⟨w,hw,he⟩ := h.dir y
  have hd : ContDiff ℝ ∞ (fun x ↦ (fderiv ℝ p x y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((hp.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const)
  refine ⟨_,(((hu.map D).act hT hp).smul hd).add (hw.act hT hp),fun L x ↦ ?_⟩
  change fderiv ℝ ((fun z : ℝ × E ↦ L (T z.1 (u z.2))) ∘ fun a ↦ (p a,id a)) x y = _
  rw [(hh L x).fderiv,map_add,map_smul]
  change fderiv ℝ p x y • L (T (p x) (D (u x))) +
    fderiv ℝ (fun a ↦ (L.comp (T (p x))) (u a)) x y = _
  rw [he,Complex.real_smul]
  rfl

theorem first (h : Generated u) : First u := by
  induction h with
  | const u => exact .const u
  | map _ A ih => exact ih.map A
  | add _ _ ih ik => exact ih.add ik
  | smul h hc ih => exact ih.smul h hc
  | act h hT hp ih => exact ih.act h hT hp

theorem smooth (h : Generated u) (L : F →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun x ↦ L (u x)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing u with
  | zero => exact contDiff_zero.mpr (L.continuous.comp h.continuous)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨h.first.diff L,by simp,contDiff_clm_apply_iff.mpr fun y ↦ ?_⟩
    obtain ⟨w,hw,he⟩ := h.first.dir y
    simp_rw [he L]
    exact ih hw

end Generated
end BMSZ.Analysis.OpenCell.Closure

namespace BMSZ.Analysis.OpenCell.Closure
open scoped ContDiff
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]

theorem Smooth.flow {T : ℝ → F →L[ℂ] F} (h : Smooth T)
    (hc : Continuous (fun z : ℝ × F ↦ T z.1 z.2))
    (hm : ∀ t s v, T (t+s) v = T t (T s v)) : Flow T := by
  obtain ⟨R,_,hR⟩ := h.differential
  refine ⟨hc,R 0,fun t v L ↦ ?_⟩
  have ht : HasDerivAt (fun s ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hd := hR (t-t) v (L.comp (T t))
  have he : (fun s ↦ L (T s v)) = (fun a ↦ (L.comp (T t)) (T a v)) ∘ fun s ↦ s-t := by
    ext s
    simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,← hm,add_sub_cancel]
  rw [he]
  simpa only [one_smul,sub_self,ContinuousLinearMap.comp_apply] using hd.scomp (h := fun s ↦ s-t) t ht


variable {G E : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : G →* (F ≃L[ℂ] F)}
    (hj : Continuous (fun z : G × F ↦ σ z.1 z.2))
    (hs : ∀ p : ℝ → G, Compact.Direction p →
      Smooth (fun t ↦ (σ (p t)).toContinuousLinearMap))

include hj hs in
theorem generated_product {a : E → G}
    (ha : Compact.Extension.Product {p | Compact.Direction p} a)
    {v : E → F} (hv : Generated v) : Generated (fun x ↦ σ (a x) (v x)) := by
  induction ha generalizing v with
  | unit =>
    simp only [map_one]
    exact hv
  | @step a _ p hp _ c ih =>
    have hf := (hs p hp).flow
      (hj.comp ((hp.cont.comp continuous_fst).prodMk continuous_snd)) (by
        intro t s w
        simp only [hp.add,map_mul]
        rfl)
    simp only [map_mul]
    exact ih (hv.act hf c.contDiff)

include hj hs in
theorem smooth_product [FiniteDimensional ℝ E] {a : E → G}
    (ha : Compact.Extension.Product {p | Compact.Direction p} a)
    (g : G) (v : F) (L : F →L[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun x ↦ L (σ (g * a x) v)) := by
  simp only [map_mul]
  exact (generated_product hj hs ha (.const v)).smooth (L.comp (σ g).toContinuousLinearMap)

end BMSZ.Analysis.OpenCell.Closure
