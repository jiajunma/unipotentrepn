import CombUnipotent.LeviExtension.Propagation

/-! # One good filtration for all continuous intertwiners -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {d : S.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : S.G →* (E →L[ℂ] E)}

attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open

/-- Every continuous operator commuting with the restriction preserves
every piece. No irreducibility of that restriction is required. -/
def Invariant (π : S.G →* (E →L[ℂ] E)) (F : Layers S.V E) : Prop :=
  ∀ T : E →L[ℂ] E, (∀ g x, T (π g x) = π g (T x)) →
    ∀ n, ∀ x ∈ F.space n, T x ∈ F.space n

theorem good_filtration (a : CasselmanWallach d π) :
    ∃ F, Layers.Good (S.native.paths d.finite) S.native.K.subtype π F ∧ Invariant π F := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  let w := a.toSmoothModerate.weakAction
  let B := derivative d w
  have r := GoodIntegral.Generation.relations d w
  obtain ⟨D,hD⟩ := a.length
  rw [differential_unique (d := d) D B] at hD
  obtain ⟨U,hU,fu,gu⟩ := Theta.generating_space d B r hD.acc
  let τ := Analysis.SectionTen.HarishChandra.action S.native.K.subtype π
  have ha : FiniteTypes τ :=
    finite_types a.admissible (fun x ↦ (a.strong x).comp continuous_subtypeVal)
  obtain ⟨R,hu,fr,hr,ht⟩ := finite_block τ ha U hU
  let F := filtration R B r hr fr
  have hf : F.Generated 1 := by
    rintro (_|n) hn
    · omega
    exact le_rfl
  have hc := step_data R B r hr fr
  refine ⟨F,hf.good (fun x ↦ by rw [map_one]; rfl) (fun g l x ↦ by rw [map_mul]; rfl)
    ⟨B,rfl⟩ (fun n ↦ (hc n).1) (fun n ↦ (hc n).2) ?_,?_⟩
  · exact fun _ hx ↦ (Theta.mem_generated d B).mp (Theta.generated_mono d B hu (gu hx))
  intro T he n
  exact stable_spaces B.act T.toLinearMap (B.intertwines_act T he B)
    (ht _ (fun k ↦ LinearMap.ext (he k.val))) n

end BMSZ.Theory.LeviExtension
