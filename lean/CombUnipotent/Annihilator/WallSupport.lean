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

/-- Regular evaluation detects the cutoff on the real coherent space. -/
theorem mem_cutoff_regular (x : Coh (U.product.system c.χ lam)) (q : Q.Q)
    (hr : R.RegularWeight (lam + q.val)) :
    x ∈ (U.data c lam).cutoff L ↔
      classAV (fun j ↦ (X.obj j).M) (x.val q) ⊆ L := by
  rw [U.mem_retained c lam L x,
    U.product.regular_AV c lam x (fun i ↦ (X.simple i).1) q hr]

end BMSZ.Counting.Continuation.AV.RealProducts
