import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallWeighted
import CombUnipotent.Annihilator.WallFibreFinite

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

/-- Absence of retained labels is equivalent to vanishing of every weighted contribution. -/
theorem irreducibles_empty_iff (h : FiniteReal X) :
    (irreducibles X c lam L μ) = ∅ ↔
      ∀ n, D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n = 0 ∨
        weight D₀ (Q.wall lam μ).subtype n = 0 := by
  have hfin : (irreducibles X c lam L μ).Finite :=
    finite_irreducibles (X := X) c lam L μ h
  constructor
  · intro hs n
    haveI : IsEmpty (irreducibles X c lam L μ) := by
      rw [hs]
      infer_instance
    have hcard : Nat.card (irreducibles X c lam L μ) = 0 :=
      Nat.card_of_isEmpty
    rw [U.weighted_cutoff c lam L μ Z P D₀ h] at hcard
    exact Nat.mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff.mp hcard) n (Finset.mem_univ n))
  · intro hall
    have hcard : Nat.card (irreducibles X c lam L μ) = 0 := by
      rw [U.weighted_cutoff c lam L μ Z P D₀ h]
      apply Finset.sum_eq_zero
      intro n hn
      exact Nat.mul_eq_zero.mpr (hall n)
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    letI := hfin.fintype
    haveI : Nonempty (irreducibles X c lam L μ) := ⟨⟨x, hx⟩⟩
    have hpos : 0 < Nat.card (irreducibles X c lam L μ) := Nat.card_pos
    exact (Nat.ne_of_gt hpos) hcard

end BMSZ.Counting.Continuation.AV.RealProducts
