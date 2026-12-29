import CombUnipotent.Homogeneous.CoverPoints

/-! # Polynomial group operations on both sheets of the cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V] (s : Cover G C)

/-- Inversion of the matrix part is the bilinear adjoint on the
isometry group, so it uses no determinant denominator. -/
theorem inverse_adjoint (g : G) :
    (s.rep g⁻¹).toLinearMap = C.bilAdjoint C (s.rep g).toLinearMap := by
  rw [map_inv]
  apply C.bilAdjoint_unique
  intro x y
  change C.B (s.rep g x) y = C.B x ((s.rep g).symm y)
  rw [← (s.compact g).1 x ((s.rep g).symm y),LinearEquiv.apply_symm_apply]

theorem polynomial_inverse :
    PolynomialVector (coverRing s) (fun g ↦ (s.rep g⁻¹).toLinearMap) := by
  simp_rw [inverse_adjoint]
  exact (matrix_polynomial s).linear _

theorem cover_inv : RegularPull (coverRing s) (coverRing s) (fun g ↦ g⁻¹) := by
  apply RegularPull.symbols_of
  rintro (l|b)
  · exact polynomial_inverse s l
  · cases b
    · change (fun g ↦ s.vacuum (g⁻¹)⁻¹) ∈ coverRing s
      simp only [inv_inv]
      exact vacuum_mem s
    · exact vacuum_inv_mem s

theorem matrix_product :
    PolynomialVector (productRing (coverRing s) (coverRing s))
      (fun x : G × G ↦ (s.rep (x.1*x.2)).toLinearMap) := by
  simp only [map_mul]
  have p := matrix_polynomial s
  exact (p.pull (RegularPull.fst _ _)).bilinear (p.pull (RegularPull.snd _ _))
    (LinearMap.mul ℂ (Module.End ℂ V))

theorem cover_mul :
    RegularPull (productRing (coverRing s) (coverRing s)) (coverRing s)
      (fun p : G × G ↦ p.1 * p.2) := by
  apply RegularPull.symbols_of
  rintro (l|b)
  · exact matrix_product s l
  · cases b
    · change (fun p : G × G ↦ s.vacuum (p.1 * p.2)⁻¹) ∈ _
      simp only [mul_inv_rev,map_mul]
      exact Subalgebra.mul_mem _ (product_right _ (vacuum_inv_mem s))
        (product_left (vacuum_inv_mem s) _)
    · change (fun p : G × G ↦ s.vacuum (p.1 * p.2)) ∈ _
      simp only [map_mul]
      exact Subalgebra.mul_mem _ (product_left (vacuum_mem s) _)
        (product_right _ (vacuum_mem s))

theorem cover_group {s : Cover G C} (hs : AC.ClassicalCover s) : GroupCoords (coverRing s) :=
  ⟨cover_finite s,cover_points hs,cover_separates hs,cover_mul s,cover_inv s⟩

end BMSZ.Homogeneous
