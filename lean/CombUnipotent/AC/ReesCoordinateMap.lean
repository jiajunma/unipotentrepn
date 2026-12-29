import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Tower

/-! # A coordinate intertwiner is linear over the polynomial ring
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k : Type} [Field k] {T X : Type} [AddCommGroup T] [Module k T] [AddCommGroup X] [Module k X]

theorem coordinate_extension {ι : Type} [Module (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Module (MvPolynomial ι k) X] [IsScalarTower k (MvPolynomial ι k) X]
    (f : T →ₗ[k] X)
    (h : ∀ i : ι, ∀ x, f (MvPolynomial.X (R := k) i • x) = MvPolynomial.X (R := k) i • f x)
    (a : MvPolynomial ι k) (x : T) :
  f (a • x) = a • f x := by
  have H : ∀ a : MvPolynomial ι k, ∀ x : T, f (a • x) = a • f x := by
    intro a
    refine MvPolynomial.induction_on
      (motive := fun a ↦ ∀ x : T, f (a • x) = a • f x) a ?_ ?_ ?_
    · intro c x
      simpa only [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul] using
        (f.map_smul c x)
    · intro b c hb hc x
      calc
        f ((b + c) • x) = f (b • x) + f (c • x) := by
          rw [add_smul, map_add]
        _ = b • f x + c • f x := by rw [hb x, hc x]
        _ = (b + c) • f x := by rw [add_smul]
    · intro b i hb x
      calc
        f ((b * MvPolynomial.X i) • x) =
            f (b • (MvPolynomial.X (R := k) i • x)) := by rw [mul_smul]
        _ = b • f (MvPolynomial.X (R := k) i • x) := hb _
        _ = b • (MvPolynomial.X (R := k) i • f x) := by rw [h i x]
        _ = (b * MvPolynomial.X i) • f x := by rw [mul_smul]
  exact H a x

end BMSZ.AC.Rees
