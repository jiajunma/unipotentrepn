import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallRegular
import CombUnipotent.Annihilator.WallPoint
import CombUnipotent.Annihilator.WallIndex
import CombUnipotent.Annihilator.WallRegularCoordinate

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

/-- A regular simple basis and the support of its labels determine the actual cutoff. -/
theorem regular_cutoff_span {C : Type} {I₀ : C → Type} (b : Basis (Σ c, I₀ c) ℂ (Coh (U.product.system c.χ lam))) (B₀ : C → Prop) (q : Q.Q) (hr : R.RegularWeight (lam + q.val)) (j : (Σ c, I₀ c) ↪ J) (hb : ∀ i, (b i).val q = irrBasis J (j i)) (hc : ∀ i, D.pbw.av (X.obj (j i)).M ⊆ L ↔ B₀ i.1) : (U.data c lam).cutoff L = cellSpan (V := Coh (U.product.system c.χ lam)) b B₀ := by
  apply le_antisymm
  · intro x hx
    rw [cellSpan, in_basal]
    intro i hi
    apply (selected_indices_iff I₀ B₀ i).mpr
    apply (hc i).mp
    apply (U.cutoff_iff_coordinates c lam L x q hr).mp hx (j i)
    rwa [U.regular_coordinate c lam b q j hb x i]
  · rw [cellSpan, basal, Submodule.span_le]
    rintro y ⟨i, hi, rfl⟩
    exact (U.cutoff_iff_simple c lam L (b i) q hr (j i) (hb i)).mpr
      ((hc i).mpr ((selected_indices_iff I₀ B₀ i).mp hi))

end BMSZ.Counting.Continuation.AV.RealProducts
