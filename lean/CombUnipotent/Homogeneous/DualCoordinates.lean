import CombUnipotent.Homogeneous.ClassicalBundle

/-! # Dualizing the vacuum keeps the classical cover and its matrix orbits -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

/-- Polynomial substitution of the inverse matrix, using the bilinear adjoint. -/
theorem adjoint_polynomial (s : Cover G C) (p : Analysis.SectionTen.Moment.Poly V) :
    ∃ q : Analysis.SectionTen.Moment.Poly V, ∀ g,
      ev (s.rep g).toLinearMap q = ev (s.rep g⁻¹).toLinearMap p := by
  let M := fun g ↦ (s.rep g).toLinearMap
  have h : PolynomialVector (linearSymbols (K := ℂ) M) (fun g ↦ (s.rep g⁻¹).toLinearMap) := by
    simp_rw [inverse_adjoint]
    exact (polynomial_linearSymbols (K := ℂ) M).linear _
  exact symbols_iff.mp (substitute_mem
    (r := fun g (l : Coordinate V) ↦ l (s.rep g⁻¹).toLinearMap) h p)

theorem dual_classical (hs : AC.ClassicalCover s) : AC.ClassicalCover (dualCover s) := by
  refine ⟨?_,?_,?_⟩
  · rcases hs.sheets with ⟨p,hp⟩ | ⟨k,hk,hv,he,hc⟩
    · obtain ⟨q,hq⟩ := adjoint_polynomial s p
      exact Or.inl ⟨q,fun g ↦ (hq g).trans (hp g⁻¹)⟩
    right
    refine ⟨k,hk,?_,he,hc⟩
    change s.vacuum k⁻¹ = -1
    rwa [inv_eq_of_mul_eq_one_right he]
  · intro g h he
    have hr : s.rep g = s.rep h := congrArg Prod.fst he
    have hv : s.vacuum g⁻¹ = s.vacuum h⁻¹ := congrArg Prod.snd he
    exact inv_injective (hs.faithful (Prod.ext (by simp [hr]) hv))
  · obtain ⟨p,hp⟩ := hs.square
    obtain ⟨q,hq⟩ := adjoint_polynomial s p
    exact ⟨q,fun g ↦ (hq g).trans (hp g⁻¹)⟩

omit [FiniteDimensional ℂ V] in
theorem dual_ring (s : Cover G C) : coverRing (dualCover s) = coverRing s := by
  apply le_antisymm
  · apply symbols_le
    rintro (l|b)
    · exact matrix_polynomial s l
    cases b
    · change (fun g ↦ s.vacuum (g⁻¹)⁻¹) ∈ _
      simp only [inv_inv]
      exact vacuum_mem s
    exact vacuum_inv_mem s
  apply symbols_le
  rintro (l|b)
  · exact matrix_polynomial (dualCover s) l
  cases b
  · exact vacuum_mem (dualCover s)
  have h := vacuum_inv_mem (dualCover s)
  change (fun g ↦ s.vacuum (g⁻¹)⁻¹) ∈ _ at h
  simp only [inv_inv] at h
  exact h

end BMSZ.Homogeneous
