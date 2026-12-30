import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # A surjective change of index preserves the sum of operator images -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω M Z I J : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    [AddCommGroup Z] [Module Ω Z]

/-- A surjective change of index preserves the sum of operator images. -/
theorem fibre_reindex (f : I → J) (hf : Function.Surjective f) (B : J → End Ω Z) :
    (⨆ i, LinearMap.range (B (f i))) = ⨆ j, LinearMap.range (B j) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact le_iSup (fun j => LinearMap.range (B j)) (f i)
  · refine iSup_le fun j => ?_
    obtain ⟨i, rfl⟩ := hf j
    exact le_iSup (fun i => LinearMap.range (B (f i))) i

end BMSZ.Theory.LeviExtension.Effective
