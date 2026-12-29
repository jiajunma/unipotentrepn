import CombUnipotent.Theory.Continuous

/-! # The action associated to a representation by continuous linear operators -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]

def action {G : Type} [Group G] (π : G →* (E →L[ℂ] E)) : Action G where
  V := E
  act := {
    toFun := fun g ↦ (π g).toLinearMap
    map_one' := LinearMap.ext fun x ↦ by rw [map_one]; rfl
    map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by rw [map_mul]; rfl }
  cont g := (π g).continuous

end BMSZ.Theory.WavefrontRow.Incidence.Germs
