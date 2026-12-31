import CombUnipotent.Annihilator.WallCells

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

/-- Simple regular values give the original coefficients of a coherent family. -/
theorem regular_coordinate {I₀ : Type} (b : Basis I₀ ℂ (Coh (U.product.system c.χ lam))) (q : Q.Q) (j : I₀ ↪ J) (hb : ∀ i, (b i).val q = irrBasis J (j i)) (x : Coh (U.product.system c.χ lam)) (i : I₀) : (irrBasis J).repr (x.val q) (j i) = b.repr x i := by
  have h :
      ((irrBasis J).coord (j i)).comp (U.product.evalAt c lam q) =
        b.coord i := by
    apply b.ext
    intro k
    change (irrBasis J).repr ((b k).val q) (j i) = b.repr (b k) i
    rw [hb k, Basis.repr_self, Basis.repr_self]
    simp only [Finsupp.single_apply]
    by_cases hki : k = i
    · subst k
      simp
    · have hji : j k ≠ j i := fun h' => hki (j.injective h')
      simp [hki, hji, Ne.symm hki, Ne.symm hji]
  have hx := congrArg
    (fun f : Coh (U.product.system c.χ lam) →ₗ[ℂ] ℂ => f x) h
  exact hx

end BMSZ.Counting.Continuation.AV.RealProducts
