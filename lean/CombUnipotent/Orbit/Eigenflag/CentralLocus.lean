import CombUnipotent.Orbit.Eigenflag.BoundedTangentSeparation
import CombUnipotent.Orbit.Eigenflag.CentralMaximum
import CombUnipotent.Orbit.Eigenflag.ProjectedRing

/-! # The reduced central locus satisfies all the top power bounds -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ δ : Type} [Finite τ]
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {S : Set (C.g × ℂ)}
  {a c : τ → TrivSqZeroExt ℂ ℂ}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

/-- The reduced special fibre inside the original base. -/
def central_locus (C : ClassicalSpace V) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) : Set (C.g × ℂ) :=
  {y | y ∈ incidence_image C T xs k ∧ y.2 = 0}

theorem central_locus_bound (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∀ y ∈ central_locus C T xs k, ∀ n, powerRank (T + y.1.val) n ≤ powerRank T n := by
  have hd : finrank ℂ V = xs.sum + 2*k := by
    simpa only [List.sum_singleton] using hc.size.symm.trans (glInduce_size hp [k])
  rintro ⟨A,s⟩ ⟨⟨P,hP⟩,hs⟩ n
  change s = 0 at hs
  subst s
  have ha := C.g.add_mem ht A.prop
  exact (((incidence_zero ha).mp hP).collapse_rank ha he hp hd n).trans_eq (hc n).symm

omit [FiniteDimensional ℂ V] [Finite τ] in
theorem vanishing_point {S : Set (C.g × ℂ)} (h : 0 ∈ S)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :
    ∃ p : MvPolynomial τ ℂ ⧸ Ideal.span (vanishing_set b S) →ₐ[ℂ] ℂ,
      ∀ f, p (Ideal.Quotient.mk _ f) = aeval (b 0) f := by
  let x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ := aeval (b 0)
  have hi : Ideal.span (vanishing_set b S) ≤ RingHom.ker x.toRingHom :=
    Ideal.span_le.mpr fun _ hf ↦ hf 0 h
  exact ⟨image_pullback x hi,fun _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
