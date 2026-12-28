import CombUnipotent.Theory.WavefrontSheetLocal

/-! # Integrating a compactly supported test on one local sheet -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
    {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {z : RealClasses C (induceComplex s (finrank ℂ P) ys)}
    {A : Set (Submodule ℂ V)} {O : Set (Chart V)} {f : Chart V → ℝ}

theorem Sheet.integral (h : Sheet hp ν M D hN hn z A O) (hf : Probe f)
    (hs : Function.support f ⊆ O) :
    Integrable ((piece hp A O).indicator (f ∘ base hp))
      ((M.μ (RealClasses.ofMatrix hN hn)).prod ν) ∧
    (∫ p, (piece hp A O).indicator (f ∘ base hp) p ∂(M.μ (RealClasses.ofMatrix hN hn)).prod ν)
      = ∫ x, f x ∂D.μ z := by
  have hi := D.test_integrable z hf
  have hm := hf.1.continuous.aestronglyMeasurable
    (μ := Measure.map (base hp)
      (((M.μ (RealClasses.ofMatrix hN hn)).prod ν).restrict (piece hp A O)))
  constructor
  · rw [integrable_indicator_iff h.measurable,IntegrableOn,
      ← integrable_map_measure hm h.base_measurable,h.liouville]
    exact hi.restrict
  rw [integral_indicator h.measurable]
  change (∫ p in piece hp A O, f (base hp p) ∂(M.μ (RealClasses.ofMatrix hN hn)).prod ν) = _
  rw [← integral_map h.base_measurable hm,h.liouville]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    not_ne_iff.mp (fun hh ↦ hx (hs hh))

end BMSZ.Theory.WavefrontRow.Incidence
