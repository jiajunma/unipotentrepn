import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- A basis indexed by the empty type forces vanishing. -/
theorem spread_empty (hb : Nonempty (Basis (Fin 0) A M)) : Subsingleton M := by
  obtain ⟨b⟩ := hb
  constructor
  intro x y
  apply b.equivFun.injective
  funext i
  exact Fin.elim0 i

end BMSZ.Theory.LeviExtension.Effective
