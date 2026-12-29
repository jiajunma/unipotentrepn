import CombUnipotent.Howe.CompactJetClosed

/-!
# Differentiating a finite compact subrepresentation

Compact generators of the smooth representation preserve every
closed invariant subspace of its compact restriction.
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

include a in
theorem axis_delta (i : CompactIndex S.space) (x : E) :
    Tendsto (delta (fun t ↦ π (compactLine d A i t).val x)) atTop
      (𝓝 (Sobolev.generator d A w i x)) := by
  have := a.poly
  have := a.count
  have := a.separated
  have he := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  have := Analysis.SectionTen.Moment.separating (X := E)
  have hp := line_direction d A i
  have h := Sobolev.weak_compact a _ hp
  obtain ⟨L,hL⟩ := h.derivative
  have e : L x = Sobolev.generator d A w i x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro v
    let σ := π.comp S.native.K.subtype
    have hd := direction_derivative (σ := σ) hp h hL x v 0
    rw [hp.zero,map_one,one_apply_eq_self] at hd
    exact hd.unique (compact_derivative d A w i x v)
  rw [← e]
  exact hL x

include a in
theorem preserves {W : Submodule ℂ E} (hc : IsClosed (W : Set E))
    (hw : Stable S.native.K.subtype π W) : Preserves (Sobolev.generator d A w) W := by
  intro i x hx
  apply hc.mem_of_tendsto (axis_delta A w a i x)
  filter_upwards with n
  exact W.smul_mem _ (W.sub_mem (hw (compactLine d A i (step n)) x hx)
    (hw (compactLine d A i 0) x hx))

variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

variable (d) in
theorem skew : Skew (Sobolev.embedding j u) (Sobolev.generator d A w) := by
  intro i x y
  change ⟪j.embed x,j.embed (Sobolev.generator d A w i y)⟫_ℂ =
    -⟪j.embed (Sobolev.generator d A w i x),j.embed y⟫_ℂ
  rw [j.pair,j.pair,Sobolev.generator,Sobolev.skew_operator d w u,neg_neg]

variable (d) in
theorem reverse_word (l : List (CompactIndex S.space)) :
    Sobolev.word d A w l = op (Sobolev.generator d A w) l.reverse := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext x
    rw [List.reverse_cons,op_reverse,Sobolev.word,ih]
    rfl

end BMSZ.Howe.CompactJet
