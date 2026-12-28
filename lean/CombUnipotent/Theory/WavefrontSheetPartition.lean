import CombUnipotent.Theory.WavefrontSheetCover

/-! # A finite partition almost everywhere for the descended integrand -/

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
variable {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {ht : RealElement C T} {hc : HasColumns T (induceComplex s (finrank ℂ P) ys)}
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)

include hs hk hd hb

theorem Branches.partition [Fintype (flags hp N T)] (B : Branches hp ν M D hN hn ht hc)
    {f : Chart V → ℝ} (hf : Function.support f ⊆ B.region) :
    (f ∘ base hp) =ᵐ[(M.μ (RealClasses.ofMatrix hN hn)).prod ν]
      fun p ↦ ∑ i, (piece hp (B.A i) (B.O i)).indicator (f ∘ base hp) p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (M.concentrated (RealClasses.ofMatrix hN hn))] with p hp'
  by_cases hh : f (base hp p) = 0
  · simp [Set.indicator,Function.comp_apply,hh]
  have hb' := hf hh
  have hq := in_fibre hp p (real_orbit (hp := hp) hp')
  obtain ⟨i,hi,hj⟩ := B.cover hs hk hd hb hb' hq
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (Set.indicator_of_mem (show p ∈ piece hp (B.A i) (B.O i) from
      ⟨hi,Set.mem_iInter.mp hb'.2 i⟩) _).symm
  intro j _ h
  exact Set.indicator_of_notMem (fun (hp'' : p ∈ piece hp (B.A j) (B.O j)) ↦ h (hj j hp''.1)) _

end BMSZ.Theory.WavefrontRow.Incidence
