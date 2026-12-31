import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallSupport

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

/-- The class of a single simple label at a regular value tests its own variety. -/
theorem cutoff_iff_simple (x : Coh (U.product.system c.χ lam)) (q : Q.Q)
    (hr : R.RegularWeight (lam + q.val)) (i : J)
    (hx : x.val q = irrBasis J i) :
    x ∈ (U.data c lam).cutoff L ↔ D.pbw.av (X.obj i).M ⊆ L := by
  rw [mem_cutoff_regular (U := U) (c := c) (lam := lam) (L := L) x q hr, hx,
    classAV_irr]

end BMSZ.Counting.Continuation.AV.RealProducts
