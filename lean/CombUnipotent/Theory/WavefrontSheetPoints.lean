import CombUnipotent.Theory.WavefrontSheetDomain

/-! # The only points above the window belong to the selected orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable {hp : Isotropic C P}

theorem real_orbit {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {x : Chart (middle C P)} (hx : x ∈ stratum (RealClasses.ofMatrix hN hn)) :
    RealOrbit hp.adapted.space N (chart.symm x) := by
  obtain ⟨h,h',he⟩ := hx
  obtain ⟨g,hg,hg'⟩ := (RealClasses.ofMatrix_eq _ _ _ _).mp he.symm
  exact ⟨g,⟨rfl,rfl,hg.1,hg.2⟩,hg'⟩

theorem class_of_flag (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    {z : RealClasses C (induceComplex s (finrank ℂ P) ys)}
    {x : Chart V} (hx : x ∈ window z) (hf : (flags hp N (chart.symm x)).Nonempty) :
    x ∈ stratum z := by
  obtain ⟨_,X,hX,g,hg,_⟩ := hf
  refine hx (hg.realElement (hp.induction_nilpotent hN hn.kill hX).1) ?_
  exact fun i ↦ ((show RealOrbit C X (chart.symm x) from ⟨g,hg⟩).ranks i).symm.trans_le
    (slice_bound hp hs hk hb hN hn hX i)

end BMSZ.Theory.WavefrontRow.Incidence
