import CombUnipotent.Theory.FineSectionsFinite

/-! # Smoothness of continuous right finite sections -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

variable [CompactSpace K]
open ContDiff

/-- The derivative along a compact one-parameter subgroup stays in the
same finite-dimensional orbit. -/
theorem derivative {f : C(K,ℂ)} (hf : RightFinite f)
    (v : orbit f) {d : ℝ → K} (hd : Direction d) :
    ∃ w : orbit f, ∀ k, HasDerivAt (fun t ↦ v.val (k*d t)) (w.val k) 0 := by
  have := orbit_finite hf
  have := Module.Finite.trans ℂ (orbit f) (R := ℝ)
  let p (t : ℝ) := rotation f hf (d t) v
  have hp : ContDiff ℝ ∞ p :=
    (OneParam.smooth (rotation f hf) (rotation_continuous _ hf) hd).clm_apply contDiff_const
  refine ⟨deriv p 0,fun k ↦ ?_⟩
  let L : orbit f →L[ℝ] ℂ :=
    ((ContinuousMap.evalCLM ℂ k).comp (orbit f).subtypeL).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt 0 (hp.differentiable (by simp) 0).hasDerivAt

theorem order {f : C(K,ℂ)} (hf : RightFinite f)
    {Z : Set (ℝ → K)} (hz : ∀ d ∈ Z, Direction d)
    (n : ℕ) (v : orbit f) : Extension.order Z v.val n := by
  induction n generalizing v with
  | zero => exact v.val.continuous
  | succ n ih =>
    rw [Extension.order]
    refine ⟨v.val.continuous,fun d hd ↦ ?_⟩
    obtain ⟨w,hw⟩ := derivative hf v (hz _ hd)
    exact ⟨w.val,ih w,hw⟩

/-- Every continuous right finite function satisfies the same smoothness
test used for the existing compact models. -/
theorem smooth {f : C(K,ℂ)} (hf : RightFinite f)
    {Z : Set (ℝ → K)} (hz : ∀ d ∈ Z, Direction d) :
    f ∈ Extension.smooth Z :=
  fun n ↦ order hf hz n ⟨f,orbit_mem f⟩

variable {H G : Type} [Group H] [Group G] {X : Action G}
    {l : X.V →L[ℂ] C(K,ℂ)} {S : Subgroup K} {a : S → ℂ} {Z : Set (ℝ → K)}

/-- A formulation valid for any presentation of the compact stabilizer,
including one with a central kernel. -/
theorem realizes (full : FullScalar l S a (Extension.smooth Z))
    (hz : ∀ d ∈ Z, Direction d) {r : H →* K} {η : H → ℂ}
    (he : ∀ s : S, ∃ h, r h = s.val ∧ η h = a s)
    (f : K → ℂ) (hc : Continuous f) (hf : RightFinite f)
    (hcov : ∀ h x, f (r h*x) = η h * f x) :
    ∃ v, ∀ k, l v k = f k := by
  have hs : (⟨f,hc⟩ : C(K,ℂ)) ∈ Set.range l := by
    apply (full _).mpr
    refine ⟨smooth (f := ⟨f,hc⟩) hf hz,fun s k ↦ ?_⟩
    obtain ⟨h,hr,hη⟩ := he s
    exact (show f (s.val*k) = a s * f k by rw [← hr,← hη,hcov])
  obtain ⟨v,hv⟩ := hs
  exact ⟨v,fun k ↦ congrArg (fun u : C(K,ℂ) ↦ u k) hv⟩

end BMSZ.Theory.FineSections
