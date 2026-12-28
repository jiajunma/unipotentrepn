import CombUnipotent.Theory.WavefrontSheetVolume
import CombUnipotent.Theory.WavefrontFamilyExpansion

/-! # The local transfer formula for each real orbit separately -/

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

theorem single_window [SFinite ν] (H : LocalCharts hp ν M D)
    (z : RealClasses hp.adapted.space ys) :
    ∃ U ∈ 𝓝 (chart T), ∀ f : Chart V → ℝ, Probe f → Function.support f ⊆ U →
      (∫ y, descend hp ν f y ∂M.μ z) =
        (Nat.card (flags hp z.out.val T) : ℝ) * ∫ x, f x ∂D.μ (RealClasses.ofMatrix ht hc) := by
  have hi := (finite hp hs hk hd hb z.out.prop.1
    (fun i ↦ (z.out.prop.2 i).le) ht hc).1
  obtain ⟨B⟩ := branches H z.out.prop.1 z.out.prop.2 ht hc hi
  let := Fintype.ofFinite (flags hp z.out.val T)
  refine ⟨B.region,B.neighbourhood,?_⟩
  intro f hf hu
  have he : RealClasses.ofMatrix z.out.prop.1 z.out.prop.2 = z := Quotient.out_eq z
  have hv := B.volume hs hk hd hb hf hu
  rwa [he] at hv

end BMSZ.Theory.WavefrontRow.Incidence
