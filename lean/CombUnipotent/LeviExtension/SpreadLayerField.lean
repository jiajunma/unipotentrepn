import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- A scalar annihilating a positive-dimensional vector space vanishes. -/
theorem spread_field {K : Type} [Field K] [Module K M] (c : K)
    (hc : c ∈ Module.annihilator K M) (h : 0 < finrank K M) : c = 0 := by
  by_contra hc0
  have hx : ∀ x : M, x = 0 := fun x =>
    (smul_eq_zero.mp (Module.mem_annihilator.mp hc x)).resolve_left hc0
  letI : Subsingleton M := ⟨fun x y => (hx x).trans (hx y).symm⟩
  have hfin : Module.finrank K M = 0 :=
    Module.finrank_eq_zero_of_subsingleton (R := K) (M := M)
  simpa [hfin] using h

end BMSZ.Theory.LeviExtension.Effective
