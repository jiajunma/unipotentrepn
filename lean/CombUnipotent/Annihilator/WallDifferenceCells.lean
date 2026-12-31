import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallCellCut
import CombUnipotent.Annihilator.WallCutDifference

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
variable {C : Type} [Fintype C]
  (W : C → FDRep ℂ (R.integralGroup lam))
  (T₀ : ByCells (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) W)
  (A₀ : N → Prop) (s : C → N)
variable (Z : Standards R Y) (P : Products T Y.obj)
  [V : AV.HighestCharacters Z] [E : AV.FunctorTest Z P U c]

include Z P V E in

/-- The defect at any wall counts the omitted copies with their stabilizer weights. -/
theorem weighted_of_regular_cells_difference (h : FiniteReal X)
    (q : Q.Q) (hr : R.RegularWeight (lam + q.val))
    (j : (Σ c, T₀.I c) ↪ J)
    (hb : ∀ i, (T₀.basal i).val q = irrBasis J (j i))
    (hc : ∀ i, D.pbw.av (X.obj (j i)).M ⊆ L ↔ A₀ (s i.1))
    (hs : ∀ c n, A₀ (s c) → D₀.mult (realize (W c)) n ≠ 0 → A₀ n) :
    Nat.card (irreducibles X c lam L μ) +
        (∑ n with A₀ n,
          (D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n -
              D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n) *
            weight D₀ (Q.wall lam μ).subtype n) =
      ∑ n with A₀ n,
        D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n *
          weight D₀ (Q.wall lam μ).subtype n := by
  obtain ⟨F₀⟩ := U.real_cell_cut c lam L D₀ W T₀ A₀ s q hr j hb hc hs
  exact U.weighted_cutoff_difference c lam L μ D₀ A₀ F₀ Z P h

end BMSZ.Counting.Continuation.AV.RealProducts
