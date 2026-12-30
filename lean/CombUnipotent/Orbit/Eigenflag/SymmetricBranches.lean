import CombUnipotent.Orbit.Eigenflag.SymmetricGraphs
import CombUnipotent.Orbit.Eigenflag.FixedPrimeCount

/-! # The punctured Cartan slice of the completed incidence image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

/-- On the full Cartan fixed scheme after inverting the scalar, each
individually fixed prime gives exactly one positive formal factor.
Both the action and the permutation are constructed here. -/
theorem symmetric_branches
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs))
    {s : MvPolynomial τ ℂ} (hs : ∀ y, aeval (b y) s = y.2) :
    let z := image_class T xs k b s
    let J := cartan_equations T xs k b
    ∃ (e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b)
      (π : Equiv.Perm (minimalPrimes (image_completion T xs k b)))
      (n : ℕ) (g : MvPowerSeries (Option (Fin n)) ℂ →ₐ[ℂ] image_completion T xs k b)
      (F : Localization.Away (Ideal.Quotient.mk J z) ≃+*
        ({p // π p = p} → Localization.Away
          (MvPowerSeries.X none : MvPowerSeries (Option (Fin n)) ℂ))),
      cartan_action T xs k b e ∧ Function.Involutive π ∧
      (∀ p, (π p).val = p.val.comap e.toRingEquiv.toRingHom) ∧
      ((Ideal.Quotient.mkₐ ℂ J).comp g).toRingHom.Finite ∧
      g (MvPowerSeries.X none) = z ∧
      ∀ y p, F (algebraMap _ _ (Ideal.Quotient.mk J (g y))) p =
        algebraMap (MvPowerSeries (Option (Fin n)) ℂ) _ y := by
  obtain ⟨e,ha,π,hπ,hp'⟩ := completed_cartan xs k b ht
  obtain ⟨n,m,q,u,W,v,L,N,_,_,_,_,_,_,_,_,⟨g,hg,hf,hz,_⟩,F,hF⟩ :=
    symmetric_graphs hp hk h₂ he ht hc ha hp' hs
  refine ⟨e,π,n,g,F,ha,hπ,hp',hf,hz,fun y p ↦ ?_⟩
  rw [hF]
  exact congrArg (algebraMap (MvPowerSeries (Option (Fin n)) ℂ) _) (hg y p)

end BMSZ.Orbit.Eigenflag
