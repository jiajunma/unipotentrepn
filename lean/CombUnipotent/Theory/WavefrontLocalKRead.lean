import CombUnipotent.Theory.WavefrontLocalKEquation
import CombUnipotent.Theory.WavefrontLocalKImplicit

/-! # Ambient differentiable coordinates for flags near the reference flag -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)
  {k : realRadical C P → C.compactGroup}
  (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)))
  (h₀ : k 0 = 1)
  (hd : ∀ v, fderiv ℝ (fun t ↦ compactMatrix (k t)) 0 v = compactLift C P v)

include hg in
theorem compactPath_continuous : Continuous k :=
  (compact_embedding C).continuous_iff.mpr hg.continuous

include hg h₀ in
theorem flagEquation_near :
    ∀ᶠ p : C.compactGroup × realRadical C P in 𝓝 (1,0),
      flagEquation hp k (compactMatrix p.1,p.2) = 0 ↔
        flagOf P p.1 = flagOf P (k p.2) := by
  have h : Continuous (fun p : C.compactGroup × realRadical C P ↦ (p.1,k p.2)) :=
    continuous_fst.prodMk ((compactPath_continuous hg).comp continuous_snd)
  have ht := h.tendsto (1,0)
  simp only [h₀] at ht
  exact (ht.eventually (compact_flag_criterion hp)).mono fun p he ↦
    (congrArg (· = (0 : realRadical C P)) (flagEquation_compact hp p.1 p.2)).to_iff.trans he

include hp hg h₀ hd in
theorem compact_read :
    ∃ r : Chart V → realRadical C P, r (compactMatrix (1 : C.compactGroup)) = 0 ∧
      ContDiffAt ℝ 1 r (compactMatrix (1 : C.compactGroup)) ∧
      ∀ᶠ p : C.compactGroup × realRadical C P in 𝓝 (1,0),
        flagOf P p.1 = flagOf P (k p.2) ↔ r (compactMatrix p.1) = p.2 := by
  obtain ⟨r,hr,hs,_,he⟩ := read_implicit (flagEquation_smooth hp hg) (flagEquation_zero hp h₀)
    (flagEquation_deriv hp hg h₀ hd)
  refine ⟨r,hr,hs,?_⟩
  have hc : Continuous (fun p : C.compactGroup × realRadical C P ↦ (compactMatrix p.1,p.2)) :=
    ((compact_embedding C).continuous.comp continuous_fst).prodMk continuous_snd
  filter_upwards [flagEquation_near hp hg h₀,(hc.tendsto (1,0)).eventually he] with p h h'
  exact h.symm.trans h'

end BMSZ.Theory.WavefrontRow.Incidence.Germs
