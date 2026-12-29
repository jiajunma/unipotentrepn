import CombUnipotent.Howe.ModerateRecovery
import CombUnipotent.Howe.SobolevGeneration
import CombUnipotent.Analysis.NativeRallisSourceDual

/-!
# Recovering the topology from an arbitrary exact-cost Hilbert norm

The norm may be any separating continuous Hilbert norm satisfying
the stated translation bound. It need not diagonalize the center,
and the center need not act by bounded operators in that norm.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure RallisRange.SourceNorms

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable (a : CasselmanWallach d π)
  (r : Scale.Controlled π) (hf : RallisRange.SourceNorms.HasForm r.p)
  (hi : ∀ x, r.p x = 0 → x = 0) (hc : RallisRange.SourceNorms.LocalGrowth d π r.p)
  (hk : ∀ (k : S.native.K) x, r.p (π k.val x) = r.p x)

include a hf hi hc hk in
theorem controlled_topology :
    SmoothTopology (⇑π ∘ S.native.K.subtype) {t | Direction t} r.p := by
  let w := a.toSmoothModerate.weakAction
  let A := (CartanAxes.exists_axes S.space S.sig).some
  constructor
  intro p hp
  obtain ⟨s,C,hC,hs,he⟩ := compact_bound d A w a r hf hi hc hk p hp
  let e := s.equivFin
  refine ⟨s.card,fun i ↦ (e.symm i).val,C,hC,fun i ↦ ?_,fun x b hb hx ↦ he x b hb ?_⟩
  · obtain ⟨l,hl⟩ := hs _ (e.symm i).prop
    simpa only [hl] using compact_word a A w l
  intro T hT
  simpa only [e.symm_apply_apply] using hx (e ⟨T,hT⟩)

variable {p : Seminorm ℂ E} (hp : Continuous p) (h : HasForm p)
  (hs : ∀ x, p x = 0 → x = 0) (he : ExactCost π p)

include a hp h hs he

theorem exact_topology :
    SmoothTopology (⇑π ∘ S.native.K.subtype) {t | Direction t} p := by
  obtain ⟨q,rfl⟩ := he.controlled hp
  exact controlled_topology d a q h hs (local_of_exact d he) he.isometry

theorem exact_words :
    WithSeminorms (wordFamily (⇑π ∘ S.native.K.subtype) {t | Direction t} p) := by
  have := a.poly
  exact word_topology hp (exact_topology d a hp h hs he)

end BMSZ.Howe.Moderate
