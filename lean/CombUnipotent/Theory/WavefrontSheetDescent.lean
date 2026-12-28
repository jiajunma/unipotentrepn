import CombUnipotent.Theory.WavefrontSheetSingle

/-! # Local descent of the leading term for any integer source cycle -/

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
variable (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb

theorem descent [SFinite ν] (H : LocalCharts hp ν M D)
    (m : OrbitCycle hp.adapted.space ys) :
    ∃ U ∈ 𝓝 (chart T), ∀ f : Chart V → ℝ, Probe f → Function.support f ⊆ U →
      leading M m (descend hp ν f) =
        (hp.orbitMap s ys m (RealClasses.ofMatrix ht hc) : ℝ) *
          ∫ x, f x ∂D.μ (RealClasses.ofMatrix ht hc) := by
  choose U hU h using single_window hs hk hd hb ht hc H
  refine ⟨⋂ i : m.support, U i.val,Filter.iInter_mem.mpr (fun i ↦ hU i.val),?_⟩
  intro f hf hu
  have he : hp.orbitMap s ys m (RealClasses.ofMatrix ht hc) =
      ∑ z ∈ m.support, m z * (Nat.card (flags hp z.out.val T) : ℤ) := by
    have he' := top_card hp hs hk hd hb ht hc (topExpansion hp m)
    rw [top_expansion] at he'
    exact he'.trans (Finset.sum_attach m.support
      (fun z ↦ m z * (Nat.card (flags hp z.out.val T) : ℤ)))
  rw [he,leading]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [h z f hf (fun _ hy ↦ Set.mem_iInter.mp (hu hy) ⟨z,hz⟩),mul_assoc]

end BMSZ.Theory.WavefrontRow.Incidence
