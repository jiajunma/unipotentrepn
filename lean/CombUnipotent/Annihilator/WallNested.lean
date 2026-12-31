import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallWeighted
import CombUnipotent.Annihilator.WallFixedMono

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

/-- Enlarging the wall stabilizer cannot increase the real fibre. -/
theorem count_antitone_wall (h : FiniteReal X) (ν : Q.Q)
    (hw : Set.range (Q.wall lam μ).subtype ⊆ Set.range (Q.wall lam ν).subtype) :
    Nat.card (irreducibles X c lam L ν) ≤ Nat.card (irreducibles X c lam L μ) := by
  rw [U.weighted_cutoff c lam L ν Z P D₀ h,
    U.weighted_cutoff c lam L μ Z P D₀ h]
  apply Finset.sum_le_sum
  intro n hn
  exact Nat.mul_le_mul (Nat.le_refl _)
    (weight_antitone D₀ (Q.wall lam μ).subtype (Q.wall lam ν).subtype n hw)

end BMSZ.Counting.Continuation.AV.RealProducts
