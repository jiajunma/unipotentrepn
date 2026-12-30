import CombUnipotent.LeviExtension.TransverseFieldTensor
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Base extension and cancellation of F give the transverse field rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (C F Ω N : Type) [CommRing C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module C N]


/-- Base extension and cancellation of F give the transverse field rank. -/
theorem transverse_field_rank (ψ : C →+* F) [Algebra C Ω] (hψ : ∀ c : C, algebraMap C Ω c = algebraMap F Ω (ψ c)) : BMSZ.Orbit.Eigenflag.puncture_rank N ψ = Module.finrank Ω (Ω ⊗[C] N) := by
  letI : Algebra C F := ψ.toAlgebra
  have hAlg (c : C) :
      algebraMap C Ω c = algebraMap F Ω (algebraMap C F c) := by
    rw [hψ c]
    rfl
  letI : IsScalarTower C F Ω := IsScalarTower.of_algebraMap_eq hAlg
  change Module.finrank F (F ⊗[C] N) = Module.finrank Ω (Ω ⊗[C] N)
  have hbc : Module.finrank Ω (Ω ⊗[F] (F ⊗[C] N)) =
      Module.finrank F (F ⊗[C] N) := by
    first
    | exact Module.finrank_baseChange
    | exact Eq.symm (Module.finrank_baseChange)
  calc
    Module.finrank F (F ⊗[C] N) =
        Module.finrank Ω (Ω ⊗[F] (F ⊗[C] N)) := hbc.symm
    _ = Module.finrank Ω (Ω ⊗[C] N) :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange C F Ω Ω N).finrank_eq

end BMSZ.Theory.LeviExtension.Effective
