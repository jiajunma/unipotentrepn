import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallWeighted
import CombUnipotent.Annihilator.WallFixedConjugate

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
variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : AV.HighestCharacters Z] [E : AV.FunctorTest Z P U c]
variable [Finite R.weyl] {N : Type} [Fintype N]
  (D₀ : Resolution (R.integralGroup lam) N)

include Z P V E D₀ in

/-- Conjugate walls give equal real-fibre cardinalities. -/
theorem count_conjugate_walls (h : FiniteReal X) (ν : Q.Q) (g : R.integralGroup lam)
    (e : ↥(Q.wall lam μ) ≃ ↥(Q.wall lam ν))
    (he : ∀ k, (Q.wall lam ν).subtype (e k) * g = g * (Q.wall lam μ).subtype k) :
    Nat.card (irreducibles X c lam L μ) = Nat.card (irreducibles X c lam L ν) := by
  rw [weighted_cutoff U c lam L μ Z P D₀ h,
    weighted_cutoff U c lam L ν Z P D₀ h]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [weight_conjugate D₀ (Q.wall lam μ).subtype
    (Q.wall lam ν).subtype n g e he]

end BMSZ.Counting.Continuation.AV.RealProducts
