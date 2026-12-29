import CombUnipotent.Orbit.Eigenflag.FibreComponents

/-! # The adic completion over a finite fibre is a product -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {ι : Type*} [Finite ι] {J : ι → Ideal A}

variable {u : AdicCompletion I A →+* ∀ i, AdicCompletion (J i) A}

theorem fibre_components.surjective {c : ℕ} (h : fibre_components u)
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (hc₀ : 1 ≤ c)
    (hu : ∀ n, (⨅ i, J i ^ (c*n)) ≤ I^n) : Function.Surjective u := by
  intro x
  obtain ⟨b,hb,hi⟩ := simultaneous_representatives hc hc₀ hu x
  obtain ⟨y,hy⟩ := completion_representative hb
  refine ⟨y,?_⟩
  funext i
  exact ext_evalₐ fun n ↦ (h _ n _ (hy n).symm i).symm.trans (hi n i)

/-- The whole fibre may be nonreduced. It is enough that its
radical be the intersection of the given comaximal ideals. -/
theorem split_completion [IsNoetherianRing A]
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (hr : I.radical = ⨅ i, J i) :
    ∃ e : AdicCompletion I A ≃+* ∀ i, AdicCompletion (J i) A,
      fibre_components e.toRingHom ∧
      ∀ b i, e (AdicCompletion.of I A b) i = AdicCompletion.of (J i) A b := by
  obtain ⟨c,hc₀,hu⟩ := cofinal_powers hc hr
  have hj (i : ι) : I ≤ J i := Ideal.le_radical.trans (hr.le.trans (iInf_le J i))
  obtain ⟨g,hg⟩ := fibre_components_exists hj
  exact ⟨RingEquiv.ofBijective g ⟨hg.injective hc₀ hu,hg.surjective hc hc₀ hu⟩,hg,hg.of⟩

/-- The splitting respects any ground algebra of A. -/
theorem split_completion_algebra (K : Type*) [CommRing K] [Algebra K A]
    [IsNoetherianRing A] (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j)))
    (hr : I.radical = ⨅ i, J i) :
    ∃ e : AdicCompletion I A ≃ₐ[K] ∀ i, AdicCompletion (J i) A,
      ∀ b i, e (AdicCompletion.of I A b) i = AdicCompletion.of (J i) A b := by
  obtain ⟨e,_,he⟩ := split_completion hc hr
  have hk (a : K) : e (algebraMap K _ a) = algebraMap K _ a := by
    funext i
    exact he (algebraMap K A a) i
  have hs (r : K) (x : AdicCompletion I A) : e (r • x) = r • e x := by
    rw [Algebra.smul_def,map_mul,hk,Algebra.smul_def]
  exact ⟨{ e with map_smul' := hs },he⟩

end BMSZ.Orbit.Eigenflag
