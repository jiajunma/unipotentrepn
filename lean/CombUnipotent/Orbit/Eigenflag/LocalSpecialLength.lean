import CombUnipotent.Orbit.Eigenflag.GraphSpecialLength
import CombUnipotent.Orbit.Eigenflag.LocalReducedFibre

/-! # Scheme-theoretic multiplicity at the generic point of the special fibre -/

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


/-- Generic length of the possibly nonreduced quotient by a
single element when its radical is prime. -/
def special_length {A : Type} [CommRing A] (s : A) (m : ℕ∞) : Prop :=
  ∃ p : PrimeSpectrum A, p.asIdeal = (Ideal.span {s} : Ideal A).radical ∧
    Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (A ⧸ Ideal.span {s})) = m

/-- A family of graphs and its canonical reduction suffice to
compute the length, even if the branches meet over the scalar zero. -/
theorem series_special_length {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    {ι : Type*} [Finite ι] {s : A} {v : A →ₐ[K] (ι → MvPowerSeries σ K)}
    {w : σ → A} {j : σ}
    (hv : GraphFamily v w s) (hs : w j = s)
    (hp : (Ideal.span {s} : Ideal A).radical.IsPrime)
    (e : (A ⧸ (Ideal.span {s} : Ideal A).radical) ≃ₐ[K]
      (MvPowerSeries σ K ⧸ Ideal.span {MvPowerSeries.X j}))
    (he : ∀ a i, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (v a i)) :
    special_length s (Nat.card ι) := by
  classical
  have : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _
  have ht : (MvPowerSeries.X j : MvPowerSeries σ K) ≠ 0 := by
    intro h
    have h' := congrArg (MvPowerSeries.coeff (Finsupp.single j 1)) h
    simp [MvPowerSeries.coeff_X] at h'
  obtain ⟨n,hn⟩ := hv.bounded
  exact ⟨⟨_,hp⟩,rfl,graph_special_length hv.injective hn
    (by rw [← hs]; exact hv.coordinates j) ht e he⟩

/-- Length with all infinitesimal structure retained in the scalar
fibre of the completed image in the positive top range. -/
theorem local_special_length (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    {s : MvPolynomial τ ℂ} (hs : ∀ a, aeval (b a) s = a.2) :
    special_length (image_class T xs k b s) (if exceptional o k xs then 2 else 1) := by
  let u := (Module.finBasis ℂ (orbit_directions C T)).equivFun
  obtain ⟨h,v,g,e,hv,_,_,hg,he',_⟩ := local_reduced_fibre b u hp hk h₂ he ht hc hs
  have := (central_planes_nonempty_finite hp hk h₂ he ht hc).2
  have hn := series_special_length (j := none) hv hg h e he'
  have hc' : Nat.card (central_planes C T xs k) = if exceptional o k xs then 2 else 1 :=
    (Nat.card_coe_set_eq {P | admissible C T xs k P}).trans (top_flag_count hp hk h₂ he ht hc)
  rw [hc'] at hn
  simpa only [apply_ite Nat.cast,Nat.cast_ofNat,Nat.cast_one] using hn

end BMSZ.Orbit.Eigenflag
