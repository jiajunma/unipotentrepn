import CombUnipotent.Analysis.IntegralFockSlice

/-! # Inverting the palindromic coordinate chart -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

open Filter Topology

private theorem strict_id {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → B} {T : E →L[ℝ] B} {R : B →L[ℝ] E}
    (hs : HasStrictFDerivAt f (T + T) 0)
    (h : ∀ u, R (T u) = u) :
    HasStrictFDerivAt (fun u ↦ (1/4:ℝ) • R (f u - f (-u)))
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0 := by
  have hz : HasStrictFDerivAt f (T+T) (-0) := by rwa [neg_zero]
  have hn := hz.comp (0:E) (hasStrictFDerivAt_id (𝕜 := ℝ) (0:E)).neg
  have hc := (R.hasStrictFDerivAt.comp (0:E) (hs.sub hn)).const_smul (1/4:ℝ)
  convert hc using 1
  ext u
  change u = (1/4 : ℝ) • R (T u + T u - (T (-u) + T (-u)))
  rw [map_neg,map_sub,map_add,map_add,map_neg,h]
  module

theorem tangentMap_apply (u : Room C) : tangentMap C u = ∑ i, u i • directions i := by
  unfold tangentMap
  generalize (Finset.univ : Finset (Schrodinger.Index C)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact congrArg (u i • directions i + ·) ih

theorem pal_chart :
    HasStrictFDerivAt (fun u ↦ D.differenceCoord (D.pal hf u))
      (ContinuousLinearEquiv.refl ℝ (Room C)).toContinuousLinearMap 0 := by
  simp only [differenceCoord,D.pal_inv]
  refine strict_id (D.pal_strict hf) ?_
  intro u
  exact (congrArg (readMatrix C) (tangentMap_apply u)).trans (readMatrix_sum u)

private theorem curve_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (h : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap 0)
    {u : ℝ → E} (ho : u 0 = f 0) (hd : DifferentiableAt ℝ u 0) :
    ∃ v : ℝ → E, v 0 = 0 ∧ DifferentiableAt ℝ v 0 ∧ (f ∘ v) =ᶠ[𝓝 0] u := by
  let g := h.localInverse f _ _
  refine ⟨g ∘ u,by rw [Function.comp_apply,ho]; exact h.localInverse_apply_image,?_,?_⟩
  · have hg : DifferentiableAt ℝ g (u 0) := by
      rw [ho]
      exact h.to_localInverse.hasFDerivAt.differentiableAt
    exact hg.comp 0 hd
  · have hu : Tendsto u (𝓝 0) (𝓝 (f 0)) := by
      rw [← ho]
      exact hd.continuousAt
    exact hu.eventually h.eventually_right_inverse

include hf in
theorem pal_curve [IsTopologicalGroup H] {g : ℝ → G} (hz : g 0 = 1)
    (hc : ContinuousAt g 0) (ha : ∀ t, D.Anti (g t))
    (hd : DifferentiableAt ℝ (D.differenceCoord ∘ g) 0) :
    ∃ (v : ℝ → Room C) (w : Room C), v 0 = 0 ∧ HasDerivAt v w 0 ∧
      (D.pal hf ∘ v) =ᶠ[𝓝 0] g := by
  have hp : D.pal hf 0 = 1 := D.pathWord_zero hf _
  obtain ⟨v,hv,hv',he⟩ := curve_local (D.pal_chart hf)
    (by rw [Function.comp_apply,hz,hp]) hd
  obtain ⟨U,hU,h₁,hi⟩ := D.difference_inj hf
  have hp' : Continuous (D.pal hf) := D.pathWord_cont hf _
  have hu : ContinuousAt (D.pal hf ∘ v) 0 := hp'.continuousAt.comp hv'.continuousAt
  refine ⟨v,_,hv,hv'.hasDerivAt,?_⟩
  filter_upwards [he,hu.eventually (hU.eventually_mem (by rw [Function.comp_apply,hv,hp]; exact h₁)),
    hc.eventually (hU.eventually_mem (by rw [hz]; exact h₁))] with t e e₁ e₂
  exact hi _ e₁ _ e₂ (D.pal_anti hf _) (ha t) e

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
