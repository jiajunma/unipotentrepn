import CombUnipotent.Analysis.BalancedVacuumGeometry
import CombUnipotent.Analysis.CompactVacuumComponent

/-! # Determinant one on the real groups with d = −1 -/

noncomputable section

namespace BMSZ.ClassicalSpace
open scoped Classical ComplexConjugate Real

open Analysis.Symplectic.Two.Fock
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

/-- Every element of the real group with d = −1 has determinant one.
This includes both real symplectic and quaternionic orthogonal groups. -/
theorem real_det_one (hd : C.d = -1) (g : C.realGroup) :
    LinearMap.det g.val.toLinearMap = 1 := by
  obtain ⟨k,b,hk,hg,_,_,hdiag,_⟩ := C.polar_decomposition g
  obtain ⟨D⟩ := hdiag 1
  change full g = 1
  rw [hg,full_mul,full_active k hk hd,one_mul,← D.power_square,full_mul,full_square]

theorem quaternionicOrthogonal_det (n : ℕ) (g : (quaternionicOrthogonal n).realGroup) :
    LinearMap.det g.val.toLinearMap = 1 :=
  (quaternionicOrthogonal n).real_det_one rfl g

end BMSZ.ClassicalSpace
