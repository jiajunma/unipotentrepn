import CombUnipotent.Analysis.RegularPlaneCoordinatesEndpoint

/-! # Passing from the usual real Lorentz plane to null coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open Real MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem null_cont : Continuous nullCoordinates := by
  change Continuous fun z : Plane ↦ (z.1+z.2,z.1-z.2)
  fun_prop

theorem null_boost (r : ℝ) (z : Plane) :
    nullCoordinates (cosh r * z.1 + sinh r * z.2,sinh r * z.1 + cosh r * z.2) =
      (exp r * (nullCoordinates z).1,exp (-r) * (nullCoordinates z).2) := by
  ext <;> simp [nullCoordinates,Real.cosh_eq,Real.sinh_eq] <;> ring

/-- Data directly in the standard form of signature (1,1). The last
condition asks only for the usual one-parameter matrices inside the
group. There are no conditions on the other connected components. -/
structure Lorentz (G : Type*) [Group G] [TopologicalSpace G] where
  ρ : G →* Module.End ℝ Plane
  faithful : Function.Injective ρ
  form : ∀ g z, (ρ g z).1^2 - (ρ g z).2^2 = z.1^2 - z.2^2
  action : ∀ z, Continuous (fun g ↦ ρ g z)
  boost : ℝ → G
  cont : Continuous boost
  matrix : ∀ r z, ρ (boost r) z =
    (cosh r * z.1 + sinh r * z.2,sinh r * z.1 + cosh r * z.2)

namespace Lorentz
variable (L : Lorentz G)

def inNull : G →* Module.End ℝ Plane where
  toFun g := nullCoordinates.toLinearMap.comp
    ((L.ρ g).comp nullCoordinates.symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro z
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    simp [mul_apply_eq_comp]

theorem inNull_apply (g : G) (z : Plane) : L.inNull g z =
    nullCoordinates (L.ρ g (nullCoordinates.symm z)) := rfl

def witt : Witt G where
  ρ := L.inNull
  faithful := by
    intro g h he
    apply L.faithful
    apply LinearMap.ext
    intro z
    have hz := DFunLike.congr_fun he (nullCoordinates z)
    simpa [inNull_apply] using hz
  form g z := by
    rw [inNull_apply,nullCoordinates_form,L.form,← nullCoordinates_form,
      nullCoordinates.apply_symm_apply]
  action z := null_cont.comp (L.action _)
  boost := L.boost
  cont := L.cont
  diagonal r z := by
    rw [inNull_apply,L.matrix,null_boost,nullCoordinates.apply_symm_apply]

def axis [IsTopologicalGroup G] : Axis G := L.witt.axis

end Lorentz
end BMSZ.Analysis.Positive.RegularPlane
