import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.UniformColumns
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.Orbit.Eigenflag.CharacterFibre
import CombUnipotent.LeviExtension.SlicePrincipalPoint

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 430000
variable {ξ : Kind} {xs : DualPart} {j : ℕ} {E : Submodule ℂ V}
    {T : End ℂ V}

/-- An ordinary fitted point avoiding two denominators. -/
theorem slice_family_select
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ys : DualPart) (D : ILS)
    (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
    (s : MvPolynomial ι ℂ)
    (hJ : J = principalEquations (signedValue (ys := ys) (D := D) b) s)
    (R : MvPolynomial ι ℂ) (hR : R ∉ J) :
    ∃ (T : End ℂ V) (ht : T ∈ C.p),
      HasColumns T ys ∧ Fits C T D ∧
        MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) s ≠ 0 ∧
        MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) R ≠ 0 := by
  classical
  rw [hJ] at hR
  obtain ⟨u, hs, hR'⟩ :=
    slice_principal_point (signedValue (ys := ys) (D := D) b) s R hR
  refine ⟨u.val.val, u.property.1, u.property.2.1, u.property.2.2, ?_, ?_⟩
  · exact hs
  · exact hR'

end BMSZ.Theory.LeviExtension.Effective
