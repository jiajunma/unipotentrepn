import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallByCells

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

/-- Construct the cell comparison on the real space and its actual submodule. -/
theorem real_cell_cut
    (q : Q.Q) (hr : R.RegularWeight (lam + q.val))
    (j : (Σ c, T₀.I c) ↪ J)
    (hb : ∀ i, (T₀.basal i).val q = irrBasis J (j i))
    (hc : ∀ i, D.pbw.av (X.obj (j i)).M ⊆ L ↔ A₀ (s i.1))
    (hs : ∀ c n, A₀ (s c) → D₀.mult (realize (W c)) n ≠ 0 → A₀ n) :
    Nonempty (Cut (V := Coh (U.product.system c.χ lam)) (X := ↥((U.data c lam).cutoff L)) D₀ A₀ C (U.product.integralAction c lam)
      (U.retainedIntegral c lam L)) := by
  obtain ⟨slice⟩ := U.cutoff_by_cells c lam L W T₀ A₀ s q hr j hb hc
  exact ⟨{ cells := W, special := s, total := T₀, slice := slice, below := hs }⟩

end BMSZ.Counting.Continuation.AV.RealProducts
