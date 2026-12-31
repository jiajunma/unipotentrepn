import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallWeighted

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
variable (A₀ : N → Prop) {C : Type} [Fintype C]
  (F₀ : Cut (V := Coh (U.product.system c.χ lam)) (X := ↥((U.data c lam).cutoff L)) D₀ A₀ C (U.product.integralAction c lam)
    (U.retainedIntegral c lam L))
variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : AV.HighestCharacters Z] [E : AV.FunctorTest Z P U c]

include F₀ Z P V E in

/-- The ambient weighted sum counts the real fibre under cell compatibility. -/
theorem weighted_cutoff_eq (h : FiniteReal X) (hc : F₀.Compatible) :
    Nat.card (irreducibles X c lam L μ) =
      ∑ n with A₀ n, D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n *
        weight D₀ (Q.wall lam μ).subtype n := by
  haveI : FiniteDimensional ℂ (Coh (U.product.system c.χ lam)) := U.finite c lam h
  haveI : FiniteDimensional ℂ ↥((U.data c lam).cutoff L) :=
    FiniteDimensional.of_injective (K := ℂ)
      (V := ↥((U.data c lam).cutoff L))
      (V₂ := ↥(Coh (U.product.system c.χ lam)))
      ((U.data c lam).cutoff L).subtype
      ((U.data c lam).cutoff L).subtype_injective
  rw [U.weighted_cutoff c lam L μ Z P D₀ h]
  symm
  calc
    (∑ n with A₀ n, D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n *
        weight D₀ (Q.wall lam μ).subtype n) =
      ∑ n with A₀ n,
        D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n *
          weight D₀ (Q.wall lam μ).subtype n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [F₀.mult_eq hc (Finset.mem_filter.mp hn).2]
    _ = ∑ n, D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n *
        weight D₀ (Q.wall lam μ).subtype n := by
      apply Finset.sum_filter_of_ne
      intro n _ hn
      by_contra hA
      apply hn
      rw [F₀.prop_5_2 hA, zero_mul]

end BMSZ.Counting.Continuation.AV.RealProducts
