import CombUnipotent.AC.ReesBracket
import CombUnipotent.AC.NoetherianFibre
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Finite polynomial generators and the two Noetherian conditions -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (U : Submodule k R)

variable (h : 1 ≤ U)
  (hc : ∀ x ∈ U, ∀ y ∈ U, x*y - y*x ∈ U)

theorem principal_generated :
    Algebra.adjoin k (Set.range (principal U h)) = ⊤ := by
  let π := quotient (words U) (increasing U h)
  have er : Set.range (principal U h) = π '' Set.range (letter U) := by
    rw [← Set.range_comp]
    rfl
  rw [er,Algebra.adjoin_image,generated]
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := quotient_onto (words U) (increasing U h) x
  exact ⟨y,by trivial,rfl⟩

theorem principal_span {ι : Type} (e : ι → U) (he : Submodule.span k (Set.range e) = ⊤) :
    Algebra.adjoin k (Set.range (principal U h ∘ e)) = ⊤ := by
  apply top_unique
  rw [← principal_generated U h]
  apply Algebra.adjoin_le
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span k (Set.range e) := by rw [he]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  | zero =>
    rw [map_zero]
    exact Subalgebra.zero_mem _
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact Subalgebra.add_mem _ hx hy
  | smul c _ _ hx =>
    rw [map_smul]
    exact Subalgebra.smul_mem _ hx c

/-- A presentation by the actual symbols of any spanning family. -/
theorem polynomial_onto {ι : Type} (e : ι → U) (he : Submodule.span k (Set.range e) = ⊤) :
    letI := fibreRing U h hc
    Function.Surjective
      (MvPolynomial.aeval (principal U h ∘ e) :
        MvPolynomial ι k →ₐ[k] Reduction (words U) (increasing U h)) := by
  let := fibreRing U h hc
  rw [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
  exact principal_span U h e he

theorem finite_type (hg : U.FG) :
    letI := fibreRing U h hc
    Algebra.FiniteType k (Reduction (words U) (increasing U h)) := by
  let := fibreRing U h hc
  let := Module.Finite.of_fg hg
  exact Algebra.FiniteType.of_surjective _
    (polynomial_onto U h hc (Module.finBasis k U) (Module.finBasis k U).span_eq)

include h hc in
theorem noetherian (hg : U.FG) :
    IsNoetherianRing (ring (words U)) ∧ IsNoetherianRing (ring (words U))ᵐᵒᵖ := by
  let := fibreRing U h hc
  let := finite_type U h hc hg
  let := Algebra.FiniteType.isNoetherianRing k (Reduction (words U) (increasing U h))
  exact noetherian_of_fibre (special U h hc) (pieces _ _)

end BMSZ.AC.Saturation.Rees
