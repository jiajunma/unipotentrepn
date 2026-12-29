import CombUnipotent.Howe.CompactJetGenerators
import CombUnipotent.Analysis.NativeFullAdmissible

/-!
# Identifying all weak compact jets

The topology estimate for the chosen Hilbert norm makes the jet
image closed. Its density in the weak domain follows from compact
approximation in the original representation.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Analysis.OpenCell.Closure Theory.GoodIntegral.Generation Theory.GoodOscillator

variable {S : ClassicalGroup} {d : S.CoverData} (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (a : CasselmanWallach d π)
variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

include a

theorem by_op (p : Seminorm ℂ E) (hp : Continuous p) :
    Sobolev.Dominated (fun T ↦ T ∈ Set.range (op (Sobolev.generator d A w)))
      (fun x ↦ ‖Sobolev.embedding j u x‖) p := by
  obtain ⟨s,C,hC,hw,he⟩ := Sobolev.compact_comparison d A w j u a p hp
  refine ⟨s,C,hC,?_,he⟩
  intro T hT
  obtain ⟨l,rfl⟩ := hw T hT
  exact ⟨l.reverse,(reverse_word d A w l).symm⟩

theorem closed_range :
    IsClosed (Set.range (jet (Sobolev.embedding j u) (Sobolev.generator d A w))) := by
  have := a.poly
  have hc := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at hc
  exact jet_closed _ _ (by_op A w a j u)

theorem range_eq_domain :
    Set.range (jet (Sobolev.embedding j u) (Sobolev.generator d A w)) =
      domain (Sobolev.embedding j u) (Sobolev.generator d A w) := by
  have := a.poly
  have := a.separated
  rw [← (closed_range A w a j u).closure_eq]
  refine jet_closure _ _ (skew d A w j u) (finiteSpace S.native.K.subtype π)
    Subtype.val (j.dense.comp a.compact_dense.denseRange_subtypeVal
      (Sobolev.embedding j u).continuous) ?_
  intro s
  obtain ⟨W,hW,hw,he⟩ := stable_finite S.native.K.subtype π s
  exact ⟨W,hW,preserves A w a W.isClosed_of_finiteDimensional hw,he⟩

theorem lifts : Lifts (Sobolev.embedding j u) (Sobolev.generator d A w) := by
  intro z hz
  obtain ⟨x,rfl⟩ := (show z ∈ Set.range (jet (Sobolev.embedding j u)
    (Sobolev.generator d A w)) by rw [range_eq_domain A w a j u];exact hz)
  exact ⟨x,rfl⟩

theorem unique_lift {z : List (CompactIndex S.space) → j.H}
    (hz : z ∈ domain (Sobolev.embedding j u) (Sobolev.generator d A w)) :
    ∃! x, jet (Sobolev.embedding j u) (Sobolev.generator d A w) x = z := by
  have h := bijective _ _ (skew d A w j u) j.dense
    (Sobolev.embedding_injective j u) (lifts A w a j u)
  obtain ⟨x,hx⟩ := h.2 ⟨z,hz⟩
  refine ⟨x,congrArg Subtype.val hx,fun y hy ↦ h.1 ?_⟩
  exact (show restrict _ _ (skew d A w j u) y = ⟨z,hz⟩ from Subtype.ext hy).trans hx.symm

end BMSZ.Howe.CompactJet
