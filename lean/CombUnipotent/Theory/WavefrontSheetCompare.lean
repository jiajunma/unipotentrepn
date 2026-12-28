import CombUnipotent.Theory.WavefrontSheetDescent

/-! # Cancelling positive orbital volumes after descent -/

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
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)

include hs hk hd hb

/-- Smooth probes separate the actual real orbit cycle. This lemma
is applied after identifying weak limits of normalized characters. -/
theorem coefficients [SFinite ν] (H : LocalCharts hp ν M D)
    (m : OrbitCycle hp.adapted.space ys) (n : OrbitCycle C (induceComplex s (finrank ℂ P) ys))
    (he : ∀ f : Chart V → ℝ, Probe f → leading D n f = leading M m (descend hp ν f)) :
    n = hp.orbitMap s ys m := by
  ext z
  induction z using Quotient.inductionOn with
  | _ a =>
    obtain ⟨T,ht,hc⟩ := a
    let z := RealClasses.ofMatrix ht hc
    obtain ⟨U,hU,h⟩ := descent hs hk hd hb ht hc H m
    have hw : window z ∈ 𝓝 (chart T) := isolate ht hc
    obtain ⟨f,hf,hu,hpos⟩ :=
      D.positive_test z (chart T) (chart_mem ht hc) (Filter.inter_mem hw hU)
    have hv := (leading_local D n z (f := f) (fun _ hy ↦ (hu hy).1)).symm.trans
      ((he f hf).trans (h f hf fun _ hy ↦ (hu hy).2))
    have hcoeff := mul_right_cancel₀ hpos.ne' hv
    exact Int.cast_injective (α := ℝ) hcoeff

end BMSZ.Theory.WavefrontRow.Incidence
