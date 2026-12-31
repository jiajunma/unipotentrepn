import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.ChartParameterKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]

/-- Every scalar killing a module kills its quotient. -/
theorem spread_quotient (P : Submodule A M) : Module.annihilator A M ≤ Module.annihilator A (M ⧸ P) := by
  intro c hc
  apply Module.mem_annihilator.mpr
  intro x
  obtain ⟨m, rfl⟩ := P.mkQ_surjective x
  rw [← map_smul, Module.mem_annihilator.mp hc m, map_zero]

end BMSZ.Theory.LeviExtension.Effective
