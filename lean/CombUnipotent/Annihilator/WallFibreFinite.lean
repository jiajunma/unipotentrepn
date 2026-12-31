import CombUnipotent.Annihilator.WallAction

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

/-- A finite block has finitely many simple labels satisfying any cutoff. -/
theorem finite_irreducibles (h : FiniteReal X) : (irreducibles X c lam L μ).Finite := by
  refine (h.2.2 (c.χ (lam + μ.val))).subset ?_
  intro i hi
  exact hi.1

end BMSZ.Counting.Continuation.AV.RealProducts
