import CombUnipotent.Theory.WavefrontSheetIntegral

/-! # The degree is constant on the target orbit -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable (hp : Isotropic C P)
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb hN hn

theorem card_eq_on {x : Chart V} (hx : x ∈ stratum (RealClasses.ofMatrix ht hc)) :
    Nat.card (flags hp N (chart.symm x)) = Nat.card (flags hp N T) := by
  obtain ⟨hr,ht',he⟩ := hx
  have hl : Below N ys := fun i ↦ (hn i).le
  have h := orbitMap_card hp hs hk hd hb hr ht' hN hl
  rw [he,orbitMap_card hp hs hk hd hb ht hc hN hl] at h
  exact_mod_cast h.symm

theorem finite_on {x : Chart V} (hx : x ∈ stratum (RealClasses.ofMatrix ht hc)) :
    Finite (flags hp N (chart.symm x)) := by
  obtain ⟨hr,ht',_⟩ := hx
  exact (finite hp hs hk hd hb hN (fun i ↦ (hn i).le) hr ht').1

end BMSZ.Theory.WavefrontRow.Incidence
