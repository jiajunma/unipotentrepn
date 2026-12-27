import CombUnipotent.Analysis.IntegralFockLift

/-! # Classical polynomial theta lifts, Lemma 8.4 and the regular part of Theorem 8.17 -/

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





variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]

open Fock BMSZ.Orbit

variable {X : Type w} {K L D : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X}
  {u : G → F.Gr →+ F.Gr} (d : Compatible s u)

include U d

theorem classical_surjection (ha : d.Algebraic) (C : Fock.Chart P Q α β)
    (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (A : Q.g → Module.End ℂ (alg F))
    (hA : ∀ u (x : alg F), (A ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩ x).val =
      F.act u x.val) :
    let R := U.realization C ho hα hβ j hF A hA
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) ∧
    (∀ n, FiniteDimensional ℂ ((R.layers α β hβ).space n)) ∧
    (∀ y, ∃ n, y ∈ (R.layers α β hβ).space n) ∧
    (∀ n l y, y ∈ (R.layers α β hβ).space n →
      (R.compactData (Fock.of_pullback α β hα)).t l y ∈ (R.layers α β hβ).space n) ∧
    Module.Finite (Poly W) (R.layers α β hβ).Gr ∧
    ∃ f : Theta (Poly V) (Poly W) a u →ₗ[Poly W] (R.layers α β hβ).Gr,
      Function.Surjective f ∧ ∀ l z, f (b.action u l z) = R.action α β hα hβ l (f z) :=
  U.lemma_8_4 d ha C hα hβ j hj hF he (U.realization C ho hα hβ j hF A hA)

variable {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {A : Associated.{w} (Poly V) G B} {Z : Associated.{w} (Poly W) H C}
  {θ : B →+ C} {xs : DualPart} {m : ℕ}

omit U d [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem chart (c : Polarized P Q xs α β) : Fock.Chart P Q α β :=
  ⟨c.dual,fun z ↦ by rw [← c.onto]; exact ⟨z,rfl⟩,LinearMap.ker_eq_bot.mp c.injective,c.adj⟩

theorem classical_bound (ha : d.Algebraic) (c : Polarized P Q xs α β)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (L₀ : Q.g → Module.End ℂ (alg F))
    (hL : ∀ u (x : alg F), (L₀ ⟨(traceDirection Q u).val,(traceDirection Q u).prop.1⟩ x).val =
      F.act u x.val)
    (hu : A.valid u) (hm : power F.Gr (input Q xs) m = ⊥)
    (hr : Reduced A Z θ b (input Q xs)) :
    let R := U.realization (chart c) c.onto c.source_map c.target_map j hF L₀ hL
    (Module.Finite (Poly W) (R.layers α β c.target_map).Gr →
      (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) →
      Z.valid (R.action α β c.source_map c.target_map)) →
    (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) ∧
      Z.value (R.action α β c.source_map c.target_map) ≤ θ (A.value u) :=
  fun ht ↦ U.theorem_8_17 d ha c j hj hF he
    (U.realization (chart c) c.onto c.source_map c.target_map j hF L₀ hL) hu hm ht hr

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
