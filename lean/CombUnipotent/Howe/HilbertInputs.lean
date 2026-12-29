import CombUnipotent.Howe.PrescribedDual
import CombUnipotent.Howe.CompactJetDirections

/-!
# Prescribed norms and compact derivatives

For a given Hilbert realization the embedding
respects all real directional derivatives. The compact word bound
and finite projections give the two ingredients for the range theorem.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

theorem embedded_direction {S : ClassicalGroup} {d : S.CoverData}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    {π : S.G →* (E →L[ℂ] E)}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    {j : E →L[ℂ] Q}
    (a : CasselmanWallach d π) (hd : DenseRange j) {p : ℝ → S.G} (hp : Direction p)
    {T : E →L[ℂ] E}
    (hT : ∀ x, Tendsto (delta (fun t ↦ π (p t) x)) atTop (𝓝 (T x))) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ j (π (p s) x)) (j (π (p t) (T x))) t := by
  refine Theory.GoodSobolev.strong hd
    ((j.continuous).comp ((a.strong (T x)).comp hp.cont)) ?_ t
  intro y r
  exact direction_derivative hp (Sobolev.weak_directions a _ hp) hT x
    ((innerSL ℂ (j y)).comp j) r

theorem compact_word_bound {S : ClassicalGroup} {d : S.CoverData}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    {π : S.G →* (E →L[ℂ] E)}
    (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π)
    (a : CasselmanWallach d π)
    (r : Scale.Controlled π) (hf : HasForm r.p) (hi : ∀ x, r.p x = 0 → x = 0)
    (hg : LocalGrowth d π r.p) (hk : ∀ (k : S.native.K) x, r.p (π k.val x) = r.p x)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    Sobolev.Dominated (fun T ↦ T ∈ Set.range (op (Sobolev.generator d A w))) r.p p := by
  obtain ⟨s, C, hC, hw, he⟩ := Moderate.compact_bound d A w a r hf hi hg hk p hp
  refine ⟨s, C, hC, ?_, he⟩
  intro T hT
  obtain ⟨l, rfl⟩ := hw T hT
  exact ⟨l.reverse, (CompactJet.reverse_word d A w l).symm⟩

theorem finite_jet_closure {S : ClassicalGroup} {d : S.CoverData}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    {π : S.G →* (E →L[ℂ] E)}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    {j : E →L[ℂ] Q}
    (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π)
    (a : CasselmanWallach d π) (hd : DenseRange j)
    (hs : Skew j (Sobolev.generator d A w)) :
    closure (Set.range (jet j (Sobolev.generator d A w))) = domain j (Sobolev.generator d A w) := by
  have := a.poly
  have := a.separated
  refine CompactJet.jet_closure j _ hs (finiteSpace S.native.K.subtype π) Subtype.val
    (hd.comp a.compact_dense.denseRange_subtypeVal j.continuous) ?_
  intro s
  obtain ⟨W, hW, hw, he⟩ := CompactJet.stable_finite S.native.K.subtype π s
  exact ⟨W, hW, CompactJet.preserves A w a W.isClosed_of_finiteDimensional hw, he⟩

end BMSZ.Howe.HilbertOrbit
