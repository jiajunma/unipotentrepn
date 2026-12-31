import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.RealCut
import CombUnipotent.Annihilator.IntegralTest
import CombUnipotent.Annihilator.Bound
import CombUnipotent.Annihilator.WallIntegral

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
variable [Finite R.weyl] {N : Type} [Fintype N]
  (D₀ : Resolution (R.integralGroup lam) N)

include Z P V E in

/-- The retained real coherent families give the exact weighted count at every wall. -/
theorem weighted_cutoff (h : FiniteReal X) :
    Nat.card (irreducibles X c lam L μ) =
      ∑ n, D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n *
        weight D₀ (Q.wall lam μ).subtype n := by
  haveI : FiniteDimensional ℂ (Coh (U.product.system c.χ lam)) :=
    U.finite c lam h
  haveI : FiniteDimensional ℂ ↥((U.data c lam).cutoff L) :=
    FiniteDimensional.of_injective (K := ℂ)
      (V := ↥((U.data c lam).cutoff L))
      (V₂ := ↥(Coh (U.product.system c.χ lam)))
      ((U.data c lam).cutoff L).subtype
      ((U.data c lam).cutoff L).subtype_injective
  rw [U.count_integral c lam L μ Z P h]
  exact D₀.induction (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L)
    (Q.wall lam μ).subtype 1

end BMSZ.Counting.Continuation.AV.RealProducts
