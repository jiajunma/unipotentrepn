import CombUnipotent.Howe.CenterLast
import CombUnipotent.Howe.CenterOdd

/-!
# The reflection interchanging two paired isotropic lines

For an adapted orthogonal basis interchange a coordinate and
its reflection in the antidiagonal. This is an isometry, and its
action on infinitesimal matrices permutes the two indices together.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module BMSZ.AC BMSZ.Howe.JointTest
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  {m : ℕ} (o : Orthogonal Q m) (i : Fin m)

def switch (i : Fin m) := Equiv.swap i i.rev

theorem switch_rev (j : Fin m) : switch i j.rev = (switch i j).rev := by
  by_cases hj : j = i
  · subst j
    simp [switch]
  by_cases hk : j = i.rev
  · subst j
    simp [switch]
  have he : j.rev ≠ i := fun e ↦ hk (Fin.rev_eq_iff.mp e)
  simp [switch,Equiv.swap_apply_def,hj,hk,he,Fin.rev_injective.ne hj]

theorem switch_twice (j : Fin m) : switch i (switch i j) = j :=
  Equiv.swap_apply_self _ _ _

def interchange : V ≃ₗ[ℂ] V :=
  o.b.symm.trans ((LinearEquiv.funCongrLeft ℂ ℂ (switch i)).trans o.b)

theorem interchange_v (j : Fin m) : interchange o i (o.v j) = o.v (switch i j) := by
  simp only [interchange,Adaptation.v,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  apply congrArg o.b
  ext k
  change (Pi.single j 1 : Fin m → ℂ) (switch i k) = (Pi.single (switch i j) 1 : Fin m → ℂ) k
  have h : switch i k = j ↔ k = switch i j := by
    constructor <;> intro e
    · rw [← e,switch_twice]
    rw [e,switch_twice]
  simp [Pi.single_apply,h]

theorem interchange_form (x y : V) :
    Q.B (interchange o i x) (interchange o i y) = Q.B x y := by
  have h (a b : Fin m) : Q.B (o.v (switch i a)) (o.v (switch i b)) = Q.B (o.v a) (o.v b) := by
    have hd (j k : Fin m) : Q.B (o.v j) (o.v k) = if j.rev = k then 1 else 0 := by
      simpa only [Adaptation.w,Fin.rev_rev] using o.dual j.rev k
    simp only [hd,← switch_rev,(switch i).injective.eq_iff]
  rw [← o.expand x,← o.expand y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,interchange_v,h]

def swapLines : Q.isometryGroup := ⟨interchange o i,interchange_form o i⟩

theorem interchange_symm (j : Fin m) :
    (swapLines o i).val.symm (o.v j) = o.v (switch i j) := by
  apply (swapLines o i).val.injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = interchange o i _
  rw [interchange_v,switch_twice]

theorem interchange_entry (X : matrixLie Q) (a b : Fin m) :
    o.entry (Isometry.adjoint (swapLines o i) X).val a b =
      o.entry X.val (switch i a) (switch i b) := by
  change o.b.symm (interchange o i (X.val ((swapLines o i).val.symm (o.v b)))) a = _
  rw [interchange_symm,interchange,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

end BMSZ.Howe.CenterIndex
