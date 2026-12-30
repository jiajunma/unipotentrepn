import CombUnipotent.AC.HomPoints

/-! # The source endomorphism in trace coordinates -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000

/-- The smaller moment composition gives the product BA. -/
theorem source_moment {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (a c : Fin n) :
  readEntry a c ((toSmall s t z).comp (toLarge s t z)) =
        (pointB s t z * pointA s t z) c a := by
  change ((Matrix.toLin' (pointB s t z)).comp (Matrix.toLin' (pointA s t z)))
    (Pi.single a (1 : ℂ)) c = _
  rw [← Matrix.toLin'_mul, Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

end BMSZ.AC.TypeA.HomSymbol
