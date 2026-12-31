import CombUnipotent.Annihilator.WallAction
import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallCutDifference
import CombUnipotent.Annihilator.WallCountSlice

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

/-- At a single wall only types with nonzero weight detect the loss. -/
theorem weighted_cutoff_iff (h : FiniteReal X) :
    Nat.card (irreducibles X c lam L μ) =
      (∑ n with A₀ n,
        D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n *
          weight D₀ (Q.wall lam μ).subtype n) ↔
      ∀ n, Active D₀ A₀ (Q.wall lam μ).subtype n →
        D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n =
          D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n := by
  haveI := U.finite c lam h
  haveI : FiniteDimensional ℂ ↥((U.data c lam).cutoff L) :=
    FiniteDimensional.of_injective (K := ℂ)
      (V := ↥((U.data c lam).cutoff L))
      (V₂ := ↥(Coh (U.product.system c.χ lam)))
      ((U.data c lam).cutoff L).subtype
      ((U.data c lam).cutoff L).subtype_injective
  constructor
  · intro he n hn
    have hdiff := U.weighted_cutoff_difference c lam L μ D₀ A₀ F₀ Z P h
    have hnm : n ∈ (Finset.univ : Finset N).filter A₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.1⟩
    have ht := Finset.single_le_sum (a := n)
      (f := fun v ↦ (D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) v -
        D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) v) *
          weight D₀ (Q.wall lam μ).subtype v)
      (fun _ _ ↦ Nat.zero_le _) hnm
    have hzero := Nat.add_left_cancel (hdiff.trans (he.symm.trans (Nat.add_zero _).symm))
    have hz : (D₀.mult (V := Coh (U.product.system c.χ lam)) (U.product.integralAction c lam) n -
        D₀.mult (V := ↥((U.data c lam).cutoff L)) (U.retainedIntegral c lam L) n) *
          weight D₀ (Q.wall lam μ).subtype n = 0 :=
      Nat.eq_zero_of_le_zero (ht.trans hzero.le)
    exact le_antisymm (F₀.mult_le n) (Nat.sub_eq_zero_iff_le.mp
      ((mul_eq_zero.mp hz).resolve_right hn.2))
  · intro he
    rw [U.count_slice c lam L μ D₀ A₀ F₀ Z P h]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    by_cases hw : weight D₀ (Q.wall lam μ).subtype n = 0
    · simp [hw]
    · have hA : A₀ n := (Finset.mem_filter.mp hn).2
      rw [he n ⟨hA, hw⟩]

end BMSZ.Counting.Continuation.AV.RealProducts
