import CombUnipotent.Orbit.Eigenflag.CompleteDifferences
import CombUnipotent.Orbit.Eigenflag.CompletedCartan

/-! # Ambient Cartan equations in the completed incidence image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}

/-- The ordinary ambient linear equations for the Cartan slice, pulled
to the completion of the whole image. -/
def cartan_equations (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) : Ideal (image_completion T xs k b) :=
  Ideal.span (Set.range fun i ↦ image_class T xs k b (X i - cartan_polynomial b (X i)))

/-- In centred coordinates these equations say that the actual matrix
lies in the Cartan slice. The parameter is unrestricted. -/
theorem cartan_equations_test (ht : T ∈ C.p) (y : C.g × ℂ) :
    (∀ i, aeval (b y) (X i - cartan_polynomial b (X i)) = 0) ↔ T + y.1.val ∈ C.p := by
  simp only [map_sub,cartan_polynomial_eval,aeval_X,sub_eq_zero]
  rw [C.p.add_mem_iff_right ht,← cartan_fixed_iff]
  exact ⟨fun h ↦ b.injective (funext h).symm,fun h i ↦ congrFun (congrArg b h.symm) i⟩

/-- Full equality of ideals. In particular the linear equations suffice
even when the fixed scheme of the image is nonreduced. -/
theorem cartan_equations_eq [IsNoetherianRing (image_completion T xs k b)]
    (ha : cartan_action T xs k b e) :
    cartan_equations T xs k b = difference_ideal e.toRingEquiv.toRingHom := by
  let J := cartan_equations T xs k b
  let f := image_class T xs k b
  have hx (i : τ) : f (X i) - e (f (X i)) ∈ J := by
    change image_class T xs k b (X i) - e (image_class T xs k b (X i)) ∈ J
    rw [ha.2,← map_sub]
    exact Ideal.subset_span ⟨i,rfl⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change image_class T xs k b (X i - cartan_polynomial b (X i)) ∈ _
    rw [map_sub,← ha.2]
    exact difference_mem _ _
  · let q := Ideal.Quotient.mkₐ ℂ J
    have h : q.comp f = (q.comp e.toAlgHom).comp f := by
      apply MvPolynomial.algHom_ext
      intro i
      exact Ideal.Quotient.eq.mpr (hx i)
    apply complete_differences (IsNoetherian.noetherian _) e.toAlgHom J
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq.mp
      (show q (f x) = q (e (f x)) from DFunLike.congr_fun h x)

end BMSZ.Orbit.Eigenflag
