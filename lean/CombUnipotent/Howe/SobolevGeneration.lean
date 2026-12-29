import CombUnipotent.Howe.SobolevTopology

/-!
# Generating the given topology by compact derivatives

A bound on each continuous seminorm by finitely many words in a
continuous norm is equivalent to generation of the topology by
the entire family of word seminorms.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Filter Topology Analysis.OpenCell.Closure

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {G : Type} {S : G → E →L[ℂ] E} {P : Set (ℝ → G)} {q : Seminorm ℂ E}

def wordFamily (S : G → E →L[ℂ] E) (P : Set (ℝ → G)) (q : Seminorm ℂ E) :
    SeminormFamily ℂ E {T // Word S P T} := fun i ↦ q.comp i.val.toLinearMap

theorem word_topology [PolynormableSpace ℂ E] (hq : Continuous q)
    (h : SmoothTopology S P q) : WithSeminorms (wordFamily S P q) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm (le_iInf fun i ↦ tendsto_iff_comap.mp ?_) ?_
  · have hc : Continuous (wordFamily S P q i) := hq.comp i.val.continuous
    simpa only [map_zero] using hc.tendsto 0
  intro U hU
  obtain ⟨p,hp,e⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).mem_iff.mp hU
  obtain ⟨n,T,c,hc,hw,he⟩ := h.out p hp
  let l : Filter E := ⨅ i, comap (wordFamily S P q i) (𝓝 0)
  let r : ℝ := 1/(c+1)
  have hr : 0 < r := by unfold r;positivity
  have hcr : c*r < 1 := by
    unfold r
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  have hv : ∀ᶠ x in l, ∀ i, q (T i x) < r := by
    apply eventually_all.mpr
    intro i
    apply mem_iInf_of_mem (⟨T i,hw i⟩ : {T // Word S P T})
    exact mem_comap.mpr ⟨Set.Iio r,gt_mem_nhds hr,fun _ hx ↦ hx⟩
  exact hv.mono fun x hx ↦ e (p.mem_ball_zero.mpr
    ((he x r hr.le fun i ↦ (hx i).le).trans_lt hcr))

theorem word_topology_iff [PolynormableSpace ℂ E] (hq : Continuous q) :
    WithSeminorms (wordFamily S P q) ↔ SmoothTopology S P q :=
  ⟨fun h ↦ smoothTopology_of_generators (T := fun i : {T // Word S P T} ↦ i.val)
    (fun i ↦ i.prop) h,word_topology hq⟩

variable {A : ClassicalGroup} {d : A.CoverData} {π : A.G →* (E →L[ℂ] E)}
  (a : CasselmanWallach d π) {H : Form E} (j : UnitaryForm.Space H)
  (u : UnitaryForm (fun g ↦ π g) H)

include a in
theorem with_compact_words :
    WithSeminorms (wordFamily (⇑π ∘ A.native.K.subtype) {p | Direction p} (normA (embedding j u))) := by
  have := a.poly
  exact word_topology (q := normA (embedding j u)) (embedding j u).continuous.norm
    (compact_topology a j u)

end BMSZ.Howe.Sobolev
