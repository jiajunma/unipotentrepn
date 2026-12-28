import CombUnipotent.Theory.WavefrontFourierTrace
import CombUnipotent.Theory.WavefrontSheetIsolation
import CombUnipotent.Theory.WavefrontVerticalCartan

/-! # Power-rank bounds on the closure of a real orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

theorem continuous_chart_pow (m : ℕ) :
    Continuous (fun x : Chart V ↦ chart ((chart.symm x)^m)) := by
  induction m with
  | zero => simpa only [pow_zero] using (continuous_const (X := Chart V)
      (y := chart (1 : Module.End ℂ V)))
  | succ m ih =>
    have h := matrixMul_continuous.comp (ih.prodMk continuous_id')
    simpa only [pow_succ,Function.uncurry,Function.comp_def,matrixMul,
      LinearEquiv.symm_apply_apply] using h

theorem stratum_closure_nilpotent {z : RealClasses C zs} {x : Chart V}
    (hx : x ∈ closure (stratum z)) : IsNilpotent (chart.symm x) := by
  obtain ⟨m,hm⟩ := z.out.prop.2.nilpotent
  have h : closure (stratum z) ⊆ {y | chart ((chart.symm y)^m) = (0 : Chart V)} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_chart_pow m) continuous_const)
    intro y hy
    obtain ⟨_,hc,_⟩ := hy
    have hp := (hc m).trans (z.out.prop.2 m).symm
    rw [powerRank,powerRank,hm,range_zero,finrank_bot] at hp
    exact (map_eq_zero_iff chart chart.injective).mpr
      (range_eq_bot.mp (Submodule.finrank_eq_zero.mp hp))
  exact ⟨m,(map_eq_zero_iff chart chart.injective).mp (h hx)⟩

theorem stratum_closure_below {z : RealClasses C zs} {x : Chart V}
    (hx : x ∈ closure (stratum z)) : Below (chart.symm x) zs := by
  let := Euclidean.topology (Module.End ℂ V)
  have he := (continuous_chart_symm (V := V)).continuousAt (x := x)
    |>.eventually (Euclidean.ranks_near (stratum_closure_nilpotent hx))
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp he
  obtain ⟨y,hy,_,hc,_⟩ := mem_closure_iff.mp hx W ho hw
  exact fun i ↦ (hW hy i).trans_eq (hc i)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
