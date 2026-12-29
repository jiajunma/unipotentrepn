import CombUnipotent.Analytic.ChainRestriction
import CombUnipotent.Analytic.ChainEntries
import CombUnipotent.Analytic.ChainRelations
import CombUnipotent.Analytic.ChainRowAction

/-! # Evaluation of linear intertwiners on generating ends -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {H : ℕ → Submodule ℂ V}

/-- Values on heads of length i+1 must be annihilated by the corresponding power. -/
abbrev ChainValues (H : ℕ → Submodule ℂ V) (m : ℕ) (U : Module.End ℂ W) :=
  ∀ i : Fin m, H i.val →ₗ[ℂ] ker (U ^ (i.val+1))

/-- The evaluation map is defined without any nilpotence assumption on the target. -/
def chainEvaluation (hh : ∀ i, Head T i (H i)) (m : ℕ) (U : Module.End ℂ W) :
    ker (Neutral.difference T U) →ₗ[ℂ] ChainValues H m U where
  toFun A i := (A.val.domRestrict (H i.val)).codRestrict (ker (U^(i.val+1)))
    (chain_map_head hh A.val A.property i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map on strings determined by a system of permissible values. -/
def chainLift (H : ℕ → Submodule ℂ V) (m : ℕ) (U : Module.End ℂ W)
    (g : ChainValues H m U) : ChainSpace H m →ₗ[ℂ] W :=
  chainExtension H m U fun i ↦ (ker (U^(i.val+1))).subtype.comp (g i)

end BMSZ.Counting.Analytic
