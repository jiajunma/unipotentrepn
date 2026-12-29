import CombUnipotent.Annihilator.FirstDegree
import CombUnipotent.Annihilator.HarmonicTest
import CombUnipotent.Annihilator.Integral

/-! # Harmonicity in each of the two variables of (3.10) -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


namespace Flag.Roots
variable (R : B.Roots) (lam : B.Weight)

def onWeight (g : R.integralGroup lam) : B.Weight → B.Weight := g.val.val
def onPoint (g : R.integralGroup lam) : B.h → B.h := R.transpose g.val

theorem weight_perm (g : R.integralGroup lam) :
    ∃ e : R.integralGroup lam ≃ R.integralGroup lam,
      ∀ h, R.onWeight lam g ∘ R.onWeight lam h = R.onWeight lam (e h) :=
  ⟨Equiv.mulLeft g, fun _ ↦ rfl⟩

theorem point_perm (g : R.integralGroup lam) :
    ∃ e : R.integralGroup lam ≃ R.integralGroup lam,
      ∀ h, R.onPoint lam g ∘ R.onPoint lam h = R.onPoint lam (e h) :=
  ⟨Equiv.mulRight g, fun h ↦ funext fun x ↦ (R.transpose_mul h.val g.val x).symm⟩

/-- Conjugating the integral group uses only its description as the
stabilizer of the root lattice coset. -/
theorem conjugate_integral (L : R.Lattice) (h : RootGeometry R)
    (u v : R.weyl) (hv : u⁻¹*v ∈ R.integralGroup lam) :
    v*u⁻¹ ∈ R.integralGroup (u.val lam) := by
  rw [← L.root_stabilizer h] at hv
  apply h.root_stabilizer
  change (u.val.symm (v.val lam) - lam) ∈ R.rootLattice at hv
  have ht := L.rootStable u _ hv
  change v.val (u.val.symm (u.val lam)) - u.val lam ∈ R.rootLattice
  rw [LinearEquiv.symm_apply_apply]
  rwa [map_sub,LinearEquiv.apply_symm_apply] at ht

def weightForm (x : B.h) (g : R.weyl) : Dual ℂ B.Weight :=
  (Dual.eval ℂ B.h x).comp g.val.toLinearMap

end Flag.Roots
end BMSZ.Counting.Continuation.AV
