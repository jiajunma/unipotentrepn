import CombUnipotent.Theory.WavefrontBranchTests
import CombUnipotent.Theory.WavefrontSheetStable

/-! # Local density at one ordinary point of a flag branch -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] flagTopology

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}

/-- The local Liouville calculation on an isolated flag. It is
enough to compute the germ of positive test integrals at the point. -/
def LocalDensity (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (M : Orbital hp.adapted.space ys) (D : Orbital C (induceComplex s (finrank ℂ P) ys)) : Prop :=
  ∀ {N T} (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys)),
    ∀ Q ∈ flags hp N T, ∀ A : Set (Submodule ℂ V), IsOpen A → Q ∈ A →
      (∀ᶠ x in 𝓝 (chart T), x ∈ stratum (RealClasses.ofMatrix ht hc) →
        ∃! R, R ∈ flags hp N (chart.symm x) ∧ R ∈ A) →
      ∃ W ∈ 𝓝 (chart T), BranchIntegrals hp ν (M.μ (RealClasses.ofMatrix hN hn))
        (D.μ (RealClasses.ofMatrix ht hc)) A W

theorem LocalDensity.charts (h : LocalDensity hp ν M D)
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P) :
    LocalCharts hp ν M D := by
  intro N T hN hn ht hc Q hQ U hU
  have hf := (finite hp hs hk hd hb hN (fun i ↦ (hn i).le) ht hc).1
  obtain ⟨A,hA,ha,hq,O,ho,ht',hx⟩ := inverse_near ht hc hf hQ hU
  obtain ⟨W,hW,hw⟩ := h hN hn ht hc Q hQ A ha hq
    (Eventually.mono (ho.mem_nhds ht') hx)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds ht') hW)
  refine ⟨A,hA,ha.mem_nhds hq,Metric.ball (chart T) r,Metric.ball_mem_nhds _ hr,
    fun x he ↦ hx x (hr' he).1,piece_measurable hp ha Metric.isOpen_ball,
    (base_measurable hp).aemeasurable,?_⟩
  exact hw.liouville Metric.isOpen_ball (hr'.trans Set.inter_subset_right)
    ((isCompact_closedBall _ _).closure_of_subset Metric.ball_subset_closedBall)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
