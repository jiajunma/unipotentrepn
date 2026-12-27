import CombUnipotent.Analysis.IntegralInfinitesimalTensor

/-! # Lemma 8.11 as a coordinate-ring isomorphism -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

open ClassicalSpace.MomentTangent
variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {xs : DualPart}
  {b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {a : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {x v : ι → ℂ}

variable {T : Module.End ℂ V}

def jointFibre (C : ClassicalSpace V) (D : ClassicalSpace W)
    (b : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (T : Module.End ℂ V) (xs : DualPart) :
    Set (ι → ℂ) :=
  {z | C.momentLeft D (b z) = T ∧
    HasColumns (C.momentRight D (b z)) (DualPart.momentDescent xs (finrank ℂ W))}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem map_test {I : Ideal (Poly W)}
    (h : ∀ p ∈ I, ev ((b x).comp (a x)) p = 0) :
    I.map (pullback a b) ≤ Jacobian.maxAt x := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  apply Ideal.mem_comap.mpr
  apply RingHom.mem_ker.mpr
  rw [← aeval_eq_eval,pullback_eval]
  exact h p hp

theorem joint_locus (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (ht : HasColumns T xs) :
    zeroLocus ℂ ((rankIdeal (D.p : Set (Module.End ℂ W)) (DualPart.momentDescent xs
      (finrank ℂ W))).map (pullback a b) ⊔ (RingHom.ker (ev T)).map (pullback b a)) =
      jointFibre C D b T xs := by
  ext z
  rw [mem_zeroLocus_iff]
  simp only [aeval_eq_eval]
  change _ ≤ Jacobian.maxAt z ↔ _
  rw [sup_le_iff]
  constructor
  · rintro ⟨hy,hx⟩
    have he := at_point (pullback_zero hx)
    have hb := below_of_zero (pullback_zero hy)
    rw [ha] at he hb
    have hz : C.momentLeft D (b z) = T := he
    exact ⟨hz,source_columns (hz.symm ▸ ht) hb h⟩
  rintro ⟨he,hy⟩
  constructor
  · apply map_test
    intro p hp
    rw [ha]
    have hp' := C.momentRight_mem_p D hd (b z)
      (by rw [← hs]; exact mem_range_self _ _)
    exact hp _ hp' (fun n ↦ (hy n).le)
  apply map_test
  intro p hp
  rw [ha,← ClassicalSpace.momentLeft,he]
  exact RingHom.mem_ker.mp hp

theorem joint_ideal (hd : C.IsHoweDual D)
    (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (ht : HasColumns T xs) :
    vanishingIdeal ℂ (jointFibre C D b T xs) =
      (rankIdeal (D.p : Set (Module.End ℂ W)) (DualPart.momentDescent xs
      (finrank ℂ W))).map (pullback a b) ⊔ (RingHom.ker (ev T)).map (pullback b a) := by
  rw [← joint_locus hd hs ha h ht,vanishingIdeal_zeroLocus_eq_radical,
    (lemma_8_11_radical hd hs hi ha h ht).radical]

omit [FiniteDimensional ℂ V] in
theorem residue_field (T : Module.End ℂ V) :
    ∃ e : Poly V ⧸ RingHom.ker (ev T) ≃+* ℂ, ∀ p, e (Ideal.Quotient.mk _ p) = ev T p :=
  ⟨RingHom.quotientKerEquivOfSurjective (f := ev T)
    (fun c ↦ ⟨MvPolynomial.C c,eval_C _⟩),fun _ ↦ rfl⟩

open scoped TensorProduct

/-- The double tensor product in Lemma 8.11 with the canonical image of every polynomial. -/
def TensorFormula {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] [SMulCommClass R S A] (I : Ideal R) (J : Ideal S)
    (K : Ideal A) : Prop :=
  ∃ e : A ⧸ K ≃+* (S ⧸ J) ⊗[S] (A ⊗[R] (R ⧸ I)),
    ∀ p, e (Ideal.Quotient.mk _ p) = (1 : S ⧸ J) ⊗ₜ[S] (p ⊗ₜ[R] (1 : R ⧸ I))

theorem tensor_formula {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] [SMulCommClass R S A] {I : Ideal R} {J : Ideal S}
    {K : Ideal A} (he : K = I.map (algebraMap R A) ⊔ J.map (algebraMap S A)) :
    TensorFormula I J K := by
  subst K
  exact ⟨_,tensor_fibre_mk I J⟩

theorem lemma_8_11 [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
    [SMulCommClass (Poly W) (Poly V) (MvPolynomial ι ℂ)]
    (h₁ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback a b)
    (h₂ : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback b a)
    (hd : C.IsHoweDual D) (hs : range b = C.polarization D) (hi : ker b = ⊥)
    (ha : ∀ z, a z = C.bilAdjoint D (b z))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (ht : HasColumns T xs) :
    TensorFormula (rankIdeal (D.p : Set (Module.End ℂ W)) (DualPart.momentDescent xs (finrank ℂ W)))
      (RingHom.ker (ev T)) (vanishingIdeal ℂ (jointFibre C D b T xs)) := by
  apply tensor_formula
  rw [h₁,h₂]
  exact joint_ideal hd hs hi ha h ht

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
