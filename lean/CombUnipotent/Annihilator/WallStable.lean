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

/-- The support cutoff is stable under the actual integral continuation action. -/
theorem integral_cutoff_stable (g : R.integralGroup lam) :
    ∀ x ∈ (U.data c lam).cutoff L,
      (U.product.integralAction c lam) g x ∈ (U.data c lam).cutoff L := by
  intro x hx
  exact (U.data c lam).stable L (Q.integralIn lam g) x hx

end BMSZ.Counting.Continuation.AV.RealProducts
