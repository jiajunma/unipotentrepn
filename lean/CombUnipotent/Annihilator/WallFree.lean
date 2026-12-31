import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallWeighted
import CombUnipotent.Annihilator.WallFixedTrivial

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
variable [Finite R.weyl] {N : Type} [Fintype N]
  (D₀ : Resolution (R.integralGroup lam) N)
variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : AV.HighestCharacters Z] [E : AV.FunctorTest Z P U c]

include Z P V E D₀ in

/-- For a trivial wall the weights are the dimensions of the irreducible types. -/
theorem count_at_free_wall (h : FiniteReal X)
    (ht : ∀ k, (Q.wall lam μ).subtype k = 1) :
    Nat.card (irreducibles X c lam L μ) =
      ∑ n, D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n * finrank ℂ (D₀.rep n).V := by
  rw [U.weighted_cutoff c lam L μ Z P D₀ h]
  apply Finset.sum_congr rfl
  intro n _
  rw [weight_trivial_image D₀ (Q.wall lam μ).subtype n ht]

end BMSZ.Counting.Continuation.AV.RealProducts
