import CombUnipotent.Analysis.IntegralInfinitesimalPullback

/-! # Stability under a related polynomial vector field and an intermediate ideal -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype ι] (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

theorem stable_map {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    {I : Ideal R} {D : Derivation ℂ R R} {E : Derivation ℂ S S} (f : R →+* S)
    (hs : Jacobian.Stable I D) (h : ∀ p, E (f p) = f (D p)) : Jacobian.Stable (I.map f) E := by
  intro g hg
  change g ∈ Submodule.span S (f '' (I : Set R)) at hg
  induction hg using Submodule.span_induction with
  | mem _ hh =>
    obtain ⟨p,hp,rfl⟩ := hh
    rw [h]
    exact Ideal.mem_map_of_mem _ (hs _ hp)
  | zero => rw [map_zero]; exact (I.map f).zero_mem
  | add p q _ _ hp hq => rw [map_add]; exact (I.map f).add_mem hp hq
  | smul r p hp ih =>
    rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul]
    exact (I.map f).add_mem ((I.map f).mul_mem_left r ih) ((I.map f).mul_mem_right _ hp)

theorem polar_locus {xs : DualPart} [FiniteDimensional ℂ V]
    {Z : Set (Module.End ℂ V)} (hz : ∀ z, (b z).comp (a z) ∈ Z) :
    (rankIdeal Z xs).map (pullback a b) ≤
      ((rankIdeal Set.univ xs).map (pullback a b)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),Ideal.map_le_iff_le_comap]
  intro p hp
  apply Ideal.mem_comap.mpr
  apply mem_vanishingIdeal_iff.mpr
  intro z he
  rw [pullback_eval]
  apply hp _ (hz z)
  apply below_of_zero (D := Set.univ)
  intro q hq
  rw [← pullback_eval]
  exact mem_zeroLocus_iff.mp he _ (Ideal.mem_map_of_mem _ hq)

theorem polar_reduced {xs : DualPart} [FiniteDimensional ℂ V]
    {Z : Set (Module.End ℂ V)} (hz : ∀ z, (b z).comp (a z) ∈ Z)
    {d : MvPolynomial ι ℂ}
    (h : OrbitFibre.RadicalOff ((rankIdeal Set.univ xs).map (pullback a b)) d) :
    OrbitFibre.RadicalOff ((rankIdeal Z xs).map (pullback a b)) d := by
  have hu : rankIdeal Set.univ xs ≤ rankIdeal Z xs :=
    fun _ hp t _ ↦ hp t (Set.mem_univ t)
  let f := algebraMap (MvPolynomial ι ℂ) (Localization.Away d)
  have h₁ := Ideal.map_mono (f := f) (polar_locus a b (xs := xs) hz)
  rw [IsLocalization.map_radical (Submonoid.powers d),h.radical] at h₁
  have he := le_antisymm h₁ (Ideal.map_mono (Ideal.map_mono hu))
  unfold OrbitFibre.RadicalOff
  change (Ideal.map f _).IsRadical
  rw [he]
  exact h

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
