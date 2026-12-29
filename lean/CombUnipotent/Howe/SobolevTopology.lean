import CombUnipotent.Howe.SobolevComparison

/-!
# The compact Sobolev topology of a smooth unitary representation

Match the infinitesimal operators with the actual difference
quotients of the lifted compact one-parameter groups. This obtains
the topology required by the closure and doubling arguments.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Filter Topology Analysis.OpenCell.Closure

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (a : CasselmanWallach d π)

include a

theorem weak_directions : WeakOn (⇑π) {p | Direction p} :=
  fun p hp x L ↦ (a.smooth p hp x L).of_le (by simp)

theorem weak_compact : WeakOn (⇑π ∘ S.native.K.subtype) {p | Direction p} := by
  intro p hp x L
  exact (a.smooth (S.native.K.subtype ∘ p)
    ⟨continuous_subtypeVal.comp hp.cont,congrArg Subtype.val hp.zero,
      fun t s ↦ congrArg Subtype.val (hp.add t s)⟩ x L).of_le (by simp)

variable (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π)

theorem generator_word (i : CompactIndex S.space) :
    Word (⇑π ∘ S.native.K.subtype) {p | Direction p} (generator d A w i) := by
  have := a.poly
  have := a.count
  have := a.separated
  have he := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  have := Analysis.SectionTen.Moment.separating (X := E)
  have hp := line_direction d A i
  have h := weak_compact a _ hp
  obtain ⟨L,hL⟩ := h.derivative
  have e : L = generator d A w i := by
    ext x
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro v
    let σ := π.comp S.native.K.subtype
    have hd := direction_derivative (σ := σ) hp h hL x v 0
    rw [hp.zero,map_one,one_apply_eq_self] at hd
    exact hd.unique (compact_derivative d A w i x v)
  rw [← e]
  exact Word.derivative (p := compactLine d A i) hp hL

theorem compact_word (l : List (CompactIndex S.space)) :
    Word (⇑π ∘ S.native.K.subtype) {p | Direction p} (word d A w l) := by
  induction l with
  | nil => exact .identity
  | cons i l ih => exact ih.comp (generator_word a A w i)

variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

theorem compact_topology :
    SmoothTopology (⇑π ∘ S.native.K.subtype) {p | Direction p} (normA (embedding j u)) := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  let w := a.toSmoothModerate.weakAction
  let A := (CartanAxes.exists_axes S.space S.sig).some
  constructor
  intro p hp
  obtain ⟨s,C,hC,hs,he⟩ := compact_comparison d A w j u a p hp
  let e := s.equivFin
  refine ⟨s.card,fun i ↦ (e.symm i).val,C,hC,fun i ↦ ?_,fun x r hr hx ↦ he x r hr ?_⟩
  · obtain ⟨l,hl⟩ := hs _ (e.symm i).prop
    simpa only [hl] using compact_word a A w l
  intro T hT
  have ht := hx (e ⟨T,hT⟩)
  simp only [e.symm_apply_apply] at ht
  exact ht

end BMSZ.Howe.Sobolev
