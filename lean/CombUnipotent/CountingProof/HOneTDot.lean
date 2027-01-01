import CombUnipotent.CountingProof.HeckeRightType

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u u'
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- The regular dot product is unchanged by an index bijection. -/
theorem transport_columnDot [Fintype W] [Fintype W'] (e : W ≃* W') (a b : W → ℂ) (a' b' : W' → ℂ) (ha : ∀ x, a' (e x) = a x) (hb : ∀ x, b' (e x) = b x) : columnDot a' b' = columnDot a b := by
  calc
    columnDot a' b' = ∑ x : W, a' (e x) * b' (e x) := by
      exact (Equiv.sum_comp e.toEquiv (fun y : W' => a' y * b' y)).symm
    _ = ∑ x : W, a x * b x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ha x, hb x]
    _ = columnDot a b := rfl

end BMSZ.Counting.Hecke
