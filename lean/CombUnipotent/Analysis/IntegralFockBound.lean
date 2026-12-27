import CombUnipotent.Analysis.IntegralFockComplex

/-! # Theorem 8.17 on regular polarizations with both complex compact groups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe w
variable {V W G H : Type*} {ι : Type w} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



open BMSZ.Orbit

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  {X : Type w} {K L D J : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X} {D₀ : Fock.Joint F ι J K}
  {u : G → F.Gr →+ F.Gr} (d : Compatible s u)
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {A : Associated.{w} (Poly V) G B} {Z : Associated.{w} (Poly W) H C}
  {θ : B →+ C} {xs : DualPart} {m : ℕ}

include U d

theorem theorem_8_17 (ha : d.Algebraic) (c : Polarized P Q xs α β)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (R : Fock.Representation hF D₀ (b.along j))
    (hu : A.valid u)
    (hm : power F.Gr (input Q xs) m = ⊥)
    (ht : Module.Finite (Poly W) (R.layers α β c.target_map).Gr →
      (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) →
      Z.valid (R.action α β c.source_map c.target_map))
    (hr : Reduced A Z θ b (input Q xs)) :
    (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) ∧
      Z.value (R.action α β c.source_map c.target_map) ≤ θ (A.value u) := by
  have hp (z) : β z ∈ P.polarization Q := by
    rw [← c.onto]
    exact ⟨z,rfl⟩
  have hT (z) : (α z).comp (β z) ∈ P.p := by
    rw [c.adj]
    exact P.momentLeft_mem_p Q c.dual _ (hp z)
  have C₀ : Fock.Chart P Q α β := ⟨c.dual,hp,LinearMap.ker_eq_bot.mp c.injective,c.adj⟩
  obtain ⟨_,_,_,_,hf,f,ho,hl⟩ := U.lemma_8_4 d ha C₀ c.source_map c.target_map j hj hF he R
  have hr' : (output P xs).map (algebraMap (Poly W) (MvPolynomial ι ℂ)) ≤
      ((input Q xs).map (algebraMap (Poly V) (MvPolynomial ι ℂ))).radical := by
    rw [c.source_map,c.target_map]
    exact regular_radical α β Q.p c.regular c.target hT
  obtain ⟨l,htr⟩ := Transport.of_radical hr' (Ideal.fg_of_isNoetherianRing _)
  have e : b.Pairs (f.comp (diagonal (Poly V) (Poly W) a u).mkQ)
      (R.action α β c.source_map c.target_map) :=
    fun l x y ↦ (hl l ((diagonal (Poly V) (Poly W) a u).mkQ (x ⊗ₜ[Poly V] y))).symm
  have hs : Preserves u (input Q xs) :=
    fun g p h ↦ ⟨_,rankIdeal_stable _ (fun _ hx ↦ Q.conj_mem_p (s.compact g⁻¹) hx) p h,d.semi g p⟩
  obtain ⟨hn,hv⟩ := (ThetaQuotient.of_map ho).bounded_upper e hs hu hm htr (ht hf) hr
  exact ⟨⟨_,hn⟩,hv⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
