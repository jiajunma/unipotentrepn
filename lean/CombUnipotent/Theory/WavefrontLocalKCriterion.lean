import CombUnipotent.Theory.WavefrontLocalKDetect

/-! # Comparing the flags of two nearby compact representatives -/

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

omit [FiniteDimensional ℂ V] in
theorem flag_equality (P : Submodule ℂ V) (g h : C.compactGroup) :
    flagOf P (g⁻¹*h) = P ↔ flagOf P g = flagOf P h := by
  exact ((compactFix_iff P (g⁻¹*h)).symm).trans (map_eq P g.val h.val).symm

theorem compact_flag_criterion :
    ∀ᶠ q : C.compactGroup × C.compactGroup in 𝓝 (1,1),
      skewProjection hp (q.1⁻¹*q.2) = 0 ↔ flagOf P q.1 = flagOf P q.2 := by
  have hc : Continuous (fun q : C.compactGroup × C.compactGroup ↦ q.1⁻¹*q.2) :=
    continuous_fst.inv.mul continuous_snd
  have h : Tendsto (fun q : C.compactGroup × C.compactGroup ↦ q.1⁻¹*q.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa only [inv_one,one_mul] using hc.tendsto (1,1)
  exact (h.eventually (skewProjection_near hp)).mono
    fun _ hh ↦ hh.trans (flag_equality _ _ _)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
