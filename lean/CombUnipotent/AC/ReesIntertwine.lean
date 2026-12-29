import CombUnipotent.AC.SliceBasis

/-! # Extending conjugation from letters to the whole slice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {Q : ClassicalSpace V}

theorem intertwine_slice {R : Type} [Ring R] [Algebra ℂ R]
    (f e : RingOf Q →ₐ[ℂ] R) (u : R)
    (h : ∀ l, f (coordinate Q l) * u = u * e (coordinate Q l)) :
  ∀ x, f x * u = u * e x := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) x
  change f (restrict Q p) * u = u * e (restrict Q p)
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [← MvPolynomial.algebraMap_eq, (restrict Q).commutes a, f.commutes a,
        e.commutes a]
      exact Algebra.commutes a u
  | add p q ihp ihq =>
      simp only [map_add, add_mul, mul_add, ihp, ihq]
  | mul_X p l ih =>
      simp only [map_mul]
      change (f (restrict Q p) * f (coordinate Q l)) * u =
        u * (e (restrict Q p) * e (coordinate Q l))
      calc
        (f (restrict Q p) * f (coordinate Q l)) * u =
            f (restrict Q p) * (f (coordinate Q l) * u) := mul_assoc _ _ _
        _ = f (restrict Q p) * (u * e (coordinate Q l)) := by rw [h l]
        _ = (f (restrict Q p) * u) * e (coordinate Q l) := (mul_assoc _ _ _).symm
        _ = (u * e (restrict Q p)) * e (coordinate Q l) := by rw [ih]
        _ = u * (e (restrict Q p) * e (coordinate Q l)) := mul_assoc _ _ _

end BMSZ.AC.Rees
