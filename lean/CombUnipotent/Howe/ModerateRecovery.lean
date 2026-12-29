import CombUnipotent.Howe.ModerateCommutation

/-!
# The compact comparison with no Casimir norm hypothesis

Apply the finite-length scale estimate to the identity with the
prescribed separating norm. The error seminorms of every order
are bounded by compact words in that same norm.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Scale
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable (a : CasselmanWallach d π)
  (r : Scale.Controlled π) (hf : RallisRange.SourceNorms.HasForm r.p)
  (hi : ∀ x, r.p x = 0 → x = 0) (hc : RallisRange.SourceNorms.LocalGrowth d π r.p)
  (hk : ∀ (k : S.native.K) x, r.p (π k.val x) = r.p x)

variable {D : Fin (rank S) → E →L[ℂ] E} (hd : ∀ i, Generates π ((coordinates d).d i) (D i))

include a hi hd in
theorem comparison (q : Controlled π) :
    PowerBound (ContinuousLinearMap.id ℂ E) r q D :=
  polynomial_bound a a.toSmoothModerate _ (fun _ _ ↦ rfl) _ _ hd
    (fixed_bound (coordinates d).axes a hd (ContinuousLinearMap.id ℂ E)
      Function.injective_id (fun _ _ ↦ rfl) r hi q)

include a hf hi hc hk

include hd in
theorem jets (q : Controlled π) (h : ByWord d A w r.p q.p) :
    ByWord d A w r.p (jet D q) := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  obtain ⟨J,hJ⟩ := hf
  have e (i) : D i = WeakAction.operator d w (toTangent S (realBasis S i)) :=
    ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun (chart_generator w hd i) x
  have hs := Dominated.sum Finset.univ (fun i x ↦ q.p (D i x)) (fun i _ ↦ by
    rw [e]
    exact derivative d A w hJ r.cont hi hc hk a h _)
  exact Dominated.mono (Dominated.add h hs) fun x ↦ (jet_apply D q x).le

theorem controlled_bound (q : Controlled π) : ByWord d A w r.p q.p := by
  have := a.poly
  have := a.count
  have := a.separated
  have he := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  have := Analysis.SectionTen.Moment.separating (X := E)
  obtain ⟨D,hD⟩ := (coordinates d).axes.generators a.toSmoothModerate
  obtain ⟨m,C,hC,hs⟩ := (comparison d a r hi hD q).scale
  have ht : ByWord d A w r.p r.p := word_small d A w r.p []
  obtain ⟨s,B,hb,hB,he⟩ := jet_moment (coordinates d) a.strong hD
    (controlled a.toSmoothModerate) (W := ByWord d A w r.p)
    (jets d A w a r hf hi hc hk hD) _ ht (m+1)
  obtain ⟨U,V,hu,hv,e⟩ := recover _ hs hC hB he
  exact Dominated.mono (Dominated.add (Dominated.scale hb hu) (Dominated.scale ht hv)) e

theorem compact_bound (p : Seminorm ℂ E) (hp : Continuous p) :
    ByWord d A w r.p p := by
  obtain ⟨q,h⟩ := controlled a.toSmoothModerate p hp
  exact Dominated.mono (controlled_bound d A w a r hf hi hc hk q) h

end BMSZ.Howe.Moderate
