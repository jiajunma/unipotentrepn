import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.UniformColumns
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.Orbit.Eigenflag.CharacterFibre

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

/-- One fitted matrix gives a point of the signed family. -/
theorem slice_family_live (ys : DualPart) (D : ILS)
    (ht : T ∈ C.p) (hc : HasColumns T ys) (hf : Fits C T D) :
    Nonempty (signedFamily C ys D) := by
  classical
  exact ⟨⟨⟨T, ht.1⟩, ht, hc, hf⟩⟩

end BMSZ.Theory.LeviExtension.Effective
