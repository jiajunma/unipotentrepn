import CombUnipotent.Orbit.Eigenflag.ExpandAtZero
import CombUnipotent.Orbit.Eigenflag.CotangentTest

/-! # The tangent test for ordinary polynomial quotients -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {K : Type*} [Field K] {τ δ : Type*} {P : Set (MvPolynomial τ K)}
  {p : MvPolynomial τ K ⧸ Ideal.span P →ₐ[K] K} {W : δ → MvPolynomial τ K}

/-- The coordinate map on an ordinary polynomial quotient. -/
def equation_coordinates (P : Set (MvPolynomial τ K)) (W : δ → MvPolynomial τ K) :
    MvPolynomial δ K →ₐ[K] MvPolynomial τ K ⧸ Ideal.span P :=
  (Ideal.Quotient.mkₐ K (Ideal.span P)).comp (aeval W)

/-- Dual vectors at the origin of the ordinary quotient solve
the original polynomial equations in the dual numbers. -/
theorem equation_dual_point (hp : ∀ i, p (Ideal.Quotient.mk _ (X i)) = 0)
    (u : MvPolynomial τ K ⧸ Ideal.span P →ₐ[K] TrivSqZeroExt K K)
    (hu : ∀ x, (u x).fst = p x) :
    ∃ a, polynomial_velocity P a ∧ ∀ f, aeval a f = u (Ideal.Quotient.mk _ f) := by
  let a (i) := u (Ideal.Quotient.mk _ (X i))
  have he : aeval a = u.comp (Ideal.Quotient.mkₐ K (Ideal.span P)) := by
    ext i : 1
    rw [aeval_X]
    rfl
  refine ⟨a,⟨fun i ↦ (hu _).trans (hp i),fun f hf ↦ ?_⟩,fun f ↦ DFunLike.congr_fun he f⟩
  rw [he,AlgHom.comp_apply]
  change u (Ideal.Quotient.mk _ f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf),map_zero]

/-- Point separation for the polynomial tests gives injectivity
of the tangent map of the coordinate algebra homomorphism. -/
theorem equation_tangent_injective (hp : ∀ i, p (Ideal.Quotient.mk _ (X i)) = 0)
    (h : ∀ a c, polynomial_velocity P a → polynomial_velocity P c →
      (∀ i, aeval a (W i) = aeval c (W i)) → a = c) :
    tangent_injective p (equation_coordinates P W) := by
  intro u v hu hv he
  obtain ⟨a,ha,hua⟩ := equation_dual_point hp u hu
  obtain ⟨c,hc,hvc⟩ := equation_dual_point hp v hv
  have heq : a = c := by
    apply h a c ha hc
    intro i
    rw [hua,hvc]
    have hi := DFunLike.congr_fun he (X i)
    simp only [equation_coordinates,AlgHom.comp_apply,aeval_X] at hi
    exact hi
  subst c
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hua f).symm.trans (hvc f)

end BMSZ.Orbit.Eigenflag
