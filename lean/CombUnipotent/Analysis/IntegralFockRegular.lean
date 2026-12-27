import CombUnipotent.Analysis.IntegralFockGraded

/-! # The graded upper bound in the polynomial oscillator model -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit TensorProduct
open scoped Classical TensorProduct

universe u
variable {K L H D V W J₀ : Type*} [Group K] [Group H] [Fintype D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {X ι : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  {F : Layers V X} {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {a : K → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) L a}
  {S : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)} {m : ℕ}
  {U : Associated.{u} (Poly V) K B} {Z : Associated.{u} (Poly W) L C}
  {θ : B →+ C} {xs : DualPart}

  {D₀ : Fock.Joint F ι J₀ K}

theorem theorem_8_17_fock
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hreg : DualPart.RegularDescent xs (finrank ℂ V)) (hdim : xs.sum = finrank ℂ W)
    (hT : ∀ z, (α z).comp (β z) ∈ T)
    (hF : Layers.Good P i r F) (R : Fock.Representation hF D₀ b)
    (k : K → (V ≃ₗ[ℂ] V))
    (hk : ∀ l x, x ∈ S → (k l).conj x ∈ S)
    (hd : ∀ l u x, r (i l) (F.act u x) = F.act (conjugate (k l) u) (r (i l) x))
    (hu : U.valid hF.compact)
    (hm : power F.Gr (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))) m = ⊥)
    (ht : (∃ n, power (R.layers α β hβ).Gr (rankIdeal T xs) n = ⊥) → Z.valid (R.action α β hα hβ))
    (hr : Reduced U Z θ b (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V)))) :
    (∃ n, power (R.layers α β hβ).Gr (rankIdeal T xs) n = ⊥) ∧ Z.value (R.action α β hα hβ) ≤ θ (U.value hF.compact) := by
  obtain ⟨ho,he⟩ := R.lemma_8_4 α β hα hβ
  exact theorem_8_17_regular α β hα hβ hreg hdim hT hF (R.layers α β hβ) (R.action α β hα hβ)
    (R.graded α β hα hβ) ho he k hk hd hu hm ht hr

end BMSZ.Analysis.SectionTen.Moment
