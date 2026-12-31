import CombUnipotent.Annihilator.WallCells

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

/-- The retained module with its integral Weyl group action, before choosing any wall. -/
abbrev retainedIntegral : Representation ℂ (R.integralGroup lam) ((U.data c lam).cutoff L) :=
  ((U.data c lam).retained L).comp (Q.integralIn lam)

/-- Inherit the additive group from the submodule of the coherent space. -/
abbrev retainedAdd : AddCommGroup ↥((U.data c lam).cutoff L) :=
  Submodule.addCommGroup (R := ℂ) (M := ↥(Coh (U.product.system c.χ lam)))
    ((U.data c lam).cutoff L)

attribute [local instance] retainedAdd

/-- Use the submodule structure belonging to this particular coherent space. -/
abbrev retainedModule : Module ℂ ↥((U.data c lam).cutoff L) :=
  ((U.data c lam).cutoff L).module

end BMSZ.Counting.Continuation.AV.RealProducts
