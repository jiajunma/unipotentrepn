import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Conjugation and linearity give the pencil identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y Z : ∀ i, End ℂ (A.row i)) (z : ℂ)

/-- Conjugation and linearity give the pencil identity. -/
theorem pencil_witt_equation (v : A.module) :
    (H.X + z • H.e.conj (sumMap Y) + z ^ 2 • H.e.conj (sumMap Z) : End ℂ V) (H.e v) =
      H.e (A.X v + z • (sumMap Y) v + z ^ 2 • (sumMap Z) v) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, H.push, map_add, map_smul]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

end BMSZ.Theory.LeviExtension.Effective
