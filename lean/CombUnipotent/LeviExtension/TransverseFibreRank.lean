import CombUnipotent.LeviExtension.TransverseTensorCharacter
import CombUnipotent.LeviExtension.TransversePointAlgebra
import CombUnipotent.LeviExtension.TransverseAwayRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank
import Mathlib.RingTheory.Localization.BaseChange
import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.EntryPolynomialTower

/-! # The transverse fibre rank is the base-change finrank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit.Eigenflag

variable (P A C F Ω N : Type) [CommRing P] [CommRing A] [CommRing C]
    [Algebra P A] [Algebra A C] [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup N] [Module P N] [Module A N] [Module C N]
    [IsScalarTower P A N] [IsScalarTower A C N]


/-- The transverse fibre rank is the base-change finrank. -/
theorem transverse_fibre_rank
    (hπ : Function.Surjective (algebraMap P A))
    (s : A) [IsLocalization.Away s C]
    (ψ : C →+* F) (α : P →+* Ω)
    (hα : ∀ p : P, algebraMap F Ω (ψ (algebraMap A C (algebraMap P A p))) = α p) :
    letI : Algebra P Ω := α.toAlgebra
    BMSZ.Orbit.Eigenflag.puncture_rank N ψ = finrank Ω (Ω ⊗[P] N) := by
  letI : Algebra P Ω := α.toAlgebra
  letI : Algebra C Ω := ((algebraMap F Ω).comp ψ).toAlgebra
  letI : Algebra A Ω :=
    (((algebraMap F Ω).comp ψ).comp (algebraMap A C)).toAlgebra
  letI : IsScalarTower A C Ω := transverse_tensor_character A C F Ω ψ
  letI : IsScalarTower P A Ω :=
    transverse_point_algebra P A C F Ω ψ α hα
  exact transverse_away_rank (P := P) (A := A) (C := C) (F := F) (Ω := Ω)
    (N := N) hπ s ψ (by intro c; rfl)

end BMSZ.Theory.LeviExtension.Effective
