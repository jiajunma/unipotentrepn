import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SlicePrincipal
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The full fitted signed family at time zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.ClassicalSpace.PolarOrbit
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Points with the given power ranks and both signed row counts. -/
def signedFamily (C : ClassicalSpace V) (ys : DualPart) (D : ILS) :=
  {T : C.g // T.val ∈ C.p ∧ HasColumns T.val ys ∧ Fits C T.val D}

/-- Evaluate at a fitted point in unshifted coordinates at time zero. -/
def signedValue {C : ClassicalSpace V} {ys : DualPart} {D : ILS} {ι : Type}
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : signedFamily C ys D) : MvPolynomial ι ℂ →+* ℂ :=
  (MvPolynomial.aeval (b (T.val, 0))).toRingHom

end BMSZ.Theory.LeviExtension.Effective
