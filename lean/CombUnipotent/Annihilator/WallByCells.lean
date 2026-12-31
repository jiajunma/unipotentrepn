import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallRegularSpan
import CombUnipotent.Annihilator.WallRestriction
import CombUnipotent.Annihilator.WallStable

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

/-- The actual support filtration has the selected diagonal entries. -/
theorem cutoff_by_cells (q : Q.Q) (hr : R.RegularWeight (lam + q.val))
    (j : (Σ c, T₀.I c) ↪ J)
    (hb : ∀ i, (T₀.basal i).val q = irrBasis J (j i))
    (hc : ∀ i, D.pbw.av (X.obj (j i)).M ⊆ L ↔ A₀ (s i.1)) :
    Nonempty (ByCells (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L)
      (fun c : {c // A₀ (s c)} ↦ W c.val)) := by
  have he : (U.data c lam).cutoff L =
      cellSpan (V := Coh (U.product.system c.χ lam)) T₀.basal (fun c => A₀ (s c)) :=
    U.regular_cutoff_span c lam L T₀.basal (fun c => A₀ (s c)) q hr j hb hc
  have hu : ∀ g, ∀ x ∈ (U.data c lam).cutoff L,
      (U.product.integralAction c lam) g x ∈ (U.data c lam).cutoff L :=
    fun g => U.integral_cutoff_stable (c := c) (lam := lam) (L := L) g
  have h := restrict_by_cells (T := T₀) (B := fun c => A₀ (s c))
    ((U.data c lam).cutoff L) hu he
  exact h

end BMSZ.Counting.Continuation.AV.RealProducts
