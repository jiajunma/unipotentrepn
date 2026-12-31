import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.RealCut
import CombUnipotent.Annihilator.IntegralTest
import CombUnipotent.Annihilator.Bound

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealProducts
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
  (L : Set (Dual ℂ D.L)) (μ : Q.Q)
  [H : AV.RootAndCentre R]

attribute [local instance] retainedAdd retainedModule
variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : AV.HighestCharacters Z] [E : AV.FunctorTest Z P U c]

include Z P V E in

/-- Restrict to the integral Weyl group before evaluating at a possibly singular wall. -/
theorem count_integral (h : FiniteReal X) :
    Nat.card (irreducibles X c lam L μ) =
      inducedMultiplicity (V := ↥((U.data c lam).cutoff L)) (Q.wall lam μ).subtype 1
        (U.retainedIntegral c lam L) := by
  rw [U.count c lam L μ Z P h]
  unfold Coefficients.trivialMultiplicity
  rw [inducedMultiplicity_eq, inducedMultiplicity_eq]
  rfl

end BMSZ.Counting.Continuation.AV.RealProducts
