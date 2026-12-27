import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Analysis.IntegralThetaEquivariant

/-! # The regular case of (8.3) and Theorem 8.17 on the actual joint space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit TensorProduct
open scoped Classical TensorProduct

universe u
variable {K L H D V W : Type*} [Group K] [Group H] [Fintype D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {X Y ι : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  {F : Layers V X} {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {a : K → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) L a}
  {S : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)} {m : ℕ}
  {U : Associated.{u} (Poly V) K B} {Z : Associated.{u} (Poly W) L C}
  {θ : B →+ C} {xs : DualPart}

/-- The target graded module is algebraic. No smooth globalization of
the algebraic theta lift is used. -/
theorem theorem_8_17_regular
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hreg : DualPart.RegularDescent xs (finrank ℂ V)) (hdim : xs.sum = finrank ℂ W)
    (hT : ∀ z, (α z).comp (β z) ∈ T)
    (hF : Layers.Good P i r F) (Y₀ : Layers W Y) (t : L → Y₀.Gr →+ Y₀.Gr)
    (f : Theta (Poly V) (Poly W) a hF.compact →ₗ[Poly W] Y₀.Gr)
    (hf : Function.Surjective f)
    (he : ∀ l z, f (b.action hF.compact l z) = t l (f z))
    (k : K → (V ≃ₗ[ℂ] V))
    (hk : ∀ l x, x ∈ S → (k l).conj x ∈ S)
    (hd : ∀ l u x, r (i l) (F.act u x) = F.act (conjugate (k l) u) (r (i l) x))
    (hu : U.valid hF.compact)
    (hm : power F.Gr (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))) m = ⊥)
    (ht : (∃ n, power Y₀.Gr (rankIdeal T xs) n = ⊥) → Z.valid t)
    (hr : Reduced U Z θ b (rankIdeal S (DualPart.momentDescent xs (finrank ℂ V)))) :
    (∃ n, power Y₀.Gr (rankIdeal T xs) n = ⊥) ∧ Z.value t ≤ θ (U.value hF.compact) := by
  let I := rankIdeal S (DualPart.momentDescent xs (finrank ℂ V))
  let J := rankIdeal T xs
  have hr' : J.map (algebraMap (Poly W) (MvPolynomial ι ℂ)) ≤
      (I.map (algebraMap (Poly V) (MvPolynomial ι ℂ))).radical := by
    rw [hα,hβ]
    exact regular_radical α β S hreg hdim hT
  obtain ⟨l,hl⟩ := Transport.of_radical hr' (Ideal.fg_of_isNoetherianRing _)
  have e : b.Pairs (f.comp (diagonal (Poly V) (Poly W) a hF.compact).mkQ) t :=
    fun l x y ↦ (he l ((diagonal (Poly V) (Poly W) a hF.compact).mkQ (x ⊗ₜ[Poly V] y))).symm
  have hp : Preserves hF.compact I :=
    hF.preserves (κ := fun l ↦ conjugate (k l)) hd (fun l ↦ rankIdeal_stable _ (hk l))
  obtain ⟨hn,hv⟩ := (ThetaQuotient.of_map hf).bounded_upper e hp hu hm hl ht hr
  exact ⟨⟨_,hn⟩,hv⟩

end BMSZ.Analysis.SectionTen.Moment
