import CombUnipotent.Howe.SobolevRecovery
import CombUnipotent.Analysis.OpenCellClosureHilbert

/-!
# Seminorm comparison for a unitarizable Casselman–Wallach action

Fix any unitary structure. Take its norm as the controlled norm
in the polynomial comparison on the identity map. Using the jet
error seminorms then gives domination by compact words alone.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Scale Filter Topology
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {H : Form E} (j : UnitaryForm.Space H)
variable (u : UnitaryForm (fun g ↦ π g) H)

def embedding (u : UnitaryForm (fun g ↦ π g) H) : E →L[ℂ] j.H :=
  ⟨j.embed,j.continuous u⟩

theorem embedding_injective : Function.Injective (embedding j u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have h := u.positive x hn
  rw [← j.norm,show j.embed x = 0 from hx,norm_zero] at h
  simp at h

include u in
theorem embedding_unitary (g : S.G) (x : E) : ‖j.embed (π g x)‖ = ‖j.embed x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [j.norm,j.norm,u.invariant]

def unitControl (u : UnitaryForm (fun g ↦ π g) H) : Controlled π where
  p := (normSeminorm ℂ j.H).comp j.embed
  cont := (embedding j u).continuous.norm
  cost _ := 1
  pos _ := one_pos
  continuous := continuous_const
  bound g x := by
    rw [one_mul]
    exact (embedding_unitary j u g x).le

theorem unitControl_separates (x : E) (h : (unitControl j u).p x = 0) : x = 0 :=
  embedding_injective j u ((norm_eq_zero.mp (show ‖embedding j u x‖ = 0 from h)).trans
    (map_zero _).symm)

variable (a : CasselmanWallach d π)
  {D : Fin (rank S) → E →L[ℂ] E} (hd : ∀ i, Generates π ((coordinates d).d i) (D i))

include a hd in
theorem unit_comparison (q : Controlled π) :
    PowerBound (ContinuousLinearMap.id ℂ E) (unitControl j u) q D :=
  polynomial_bound a a.toSmoothModerate _ (fun _ _ ↦ rfl) _ _ hd
    (fixed_bound (coordinates d).axes a hd (ContinuousLinearMap.id ℂ E)
      Function.injective_id (fun _ _ ↦ rfl) (unitControl j u) (unitControl_separates j u) q)

include a u hd in
theorem jet_compact (q : Controlled π) (h : ByCompact d A w j q.p) :
    ByCompact d A w j (jet D q) := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  have e (i) : D i = WeakAction.operator d w (toTangent S (realBasis S i)) :=
    ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun (chart_generator w hd i) x
  have hs := Dominated.sum Finset.univ (fun i x ↦ q.p (D i x)) (fun i _ ↦ by
    rw [e]
    exact differentiate d A w j a u h _)
  exact Dominated.mono (Dominated.add h hs) fun x ↦ (jet_apply D q x).le

include a u in
theorem controlled_compact (q : Controlled π) : ByCompact d A w j q.p := by
  have := a.poly
  have := a.count
  have := a.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := Analysis.SectionTen.Moment.separating (X := E)
  obtain ⟨D,hD⟩ := (coordinates d).axes.generators a.toSmoothModerate
  obtain ⟨m,C,hC,hs⟩ := (unit_comparison d j u a hD q).scale
  have hp : ByCompact d A w j (unitControl j u).p := empty_bound d A w j
  obtain ⟨s,B,hb,hB,he⟩ := jet_moment (coordinates d) a.strong hD
    (controlled a.toSmoothModerate) (W := ByCompact d A w j)
    (jet_compact d A w j u a hD) _ hp (m+1)
  obtain ⟨U,V,hu,hv,e⟩ := recover _ hs hC hB he
  exact Dominated.mono (Dominated.add (Dominated.scale hb hu) (Dominated.scale hp hv)) e

include a u in
theorem compact_comparison (p : Seminorm ℂ E) (hp : Continuous p) :
    ByCompact d A w j p := by
  obtain ⟨q,h⟩ := controlled a.toSmoothModerate p hp
  exact Dominated.mono (controlled_compact d A w j u a q) h

end BMSZ.Howe.Sobolev
