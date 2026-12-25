import CombUnipotent.Orbit.QuaternionicQuotient
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The complex determinant of an invertible quaternionic-linear map -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : V →ₗ⋆[ℂ] V} {C : ClassicalSpace V} {f : V ≃ₗ[ℂ] V}

/-- Repeatedly divide by the quaternionic line through an eigenvector.
This does not require diagonalizability or a Hermitian metric. -/
theorem JSquare.det_positive {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : V →ₗ⋆[ℂ] V} {f : V ≃ₗ[ℂ] V} (hj : JSquare true J) (hf : Intertwines J J f.toLinearMap) :
    ∃ r : ℝ, 0 < r ∧ LinearMap.det f.toLinearMap = (r : ℂ) := by
  rcases subsingleton_or_nontrivial V with h|h
  · exact ⟨1,one_pos,by rw [det_eq_one_of_subsingleton,Complex.ofReal_one]⟩
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue f.toLinearMap
  obtain ⟨x,hx⟩ := ha.exists_hasEigenvector
  have he : f x = a • x := hx.apply_eq_smul
  have hn : a ≠ 0 := fun h ↦ hx.2 (f.injective (by rw [he,h,zero_smul,map_zero]))
  obtain ⟨K,g,hK,hg,hd⟩ := hj.quotient_step hf he hx.2
  obtain ⟨r,hr,hr'⟩ := JSquare.det_positive hK hg
  rw [hr'] at hd
  refine ⟨Complex.normSq a / r,div_pos (Complex.normSq_pos.mpr hn) hr,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr hr.ne')]
  exact hd
termination_by finrank ℂ V
decreasing_by
  have hh := (range (JSquare.line J x)).finrank_quotient_add_finrank
  rw [finrank_range_of_inj (hj.line_injective hx.2),Module.finrank_prod] at hh
  simp only [Module.finrank_self] at hh
  omega

/-- In particular the full group commuting with a quaternionic J and
preserving B already fixes the top wedge. -/
theorem det_quaternionic (hq : C.ε * C.d = -1) (hf : f ∈ C.realGroup) :
    LinearMap.det f.toLinearMap = 1 := by
  have hj : JSquare true C.J := JSquare.of_classical hq
  obtain ⟨r,hr,he⟩ := hj.det_positive (f := f) hf.2
  rcases det_isometry hf.1 with h|h
  · exact h
  · have hh := congrArg Complex.re (he.symm.trans h)
    simp at hh
    linarith

end BMSZ.Orbit
