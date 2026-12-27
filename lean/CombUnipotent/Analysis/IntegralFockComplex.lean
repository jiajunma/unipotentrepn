import CombUnipotent.Analysis.IntegralFockDiagonal
import CombUnipotent.Analysis.IntegralFockRegular

/-! # Lemma 8.4 with the complex source coinvariants and finite generation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct

variable {R S K G H A M : Type*} [CommRing R] [CommRing S] [AddCommGroup A]
  [Module R A] [Module S A] [SMulCommClass R S A] [AddCommGroup M] [Module R M]
  {a : G → A → A} {u : G → M →+ M}

namespace TargetMove

def along (b : TargetMove R S H a) (j : K → G) : TargetMove R S H (a ∘ j) where
  move := b.move
  semi := b.semi
  commute l k := b.commute l (j k)

theorem along_action (b : TargetMove R S H a) (j : K → G) (v : K → M →+ M)
    (e : diagonal R S a u = diagonal R S (a ∘ j) v) (l : H) (z : Theta R S a u) :
    (Submodule.quotEquivOfEq _ _ e) (b.action u l z) =
      (b.along j).action v l ((Submodule.quotEquivOfEq _ _ e) z) := by
  obtain ⟨x,rfl⟩ := (diagonal R S a u).mkQ_surjective z
  change (Submodule.quotEquivOfEq _ _ e) (Submodule.Quotient.mk (b.tensor M l x)) =
    (b.along j).action v l ((Submodule.quotEquivOfEq _ _ e) (Submodule.Quotient.mk x))
  rw [Submodule.quotEquivOfEq_mk,Submodule.quotEquivOfEq_mk]
  rfl

end TargetMove
end BMSZ.Analysis.SectionTen.Moment


namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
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
  {X K L D J : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X} {D₀ : Fock.Joint F ι J K}
  {u : G → F.Gr →+ F.Gr} (d : Compatible s u)

include U d

theorem lemma_8_4 (ha : d.Algebraic) (C : Fock.Chart P Q α β)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (R : Fock.Representation hF D₀ (b.along j)) :
    Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u) ∧
    (∀ n, FiniteDimensional ℂ ((R.layers α β hβ).space n)) ∧
    (∀ y, ∃ n, y ∈ (R.layers α β hβ).space n) ∧
    (∀ n l y, y ∈ (R.layers α β hβ).space n →
      (R.compactData (Fock.of_pullback α β hα)).t l y ∈ (R.layers α β hβ).space n) ∧
    Module.Finite (Poly W) (R.layers α β hβ).Gr ∧
    ∃ f : Theta (Poly V) (Poly W) a u →ₗ[Poly W] (R.layers α β hβ).Gr,
      Function.Surjective f ∧ ∀ l z, f (b.action u l z) = R.action α β hα hβ l (f z) := by
  have := hF.good
  have e := U.diagonal_eq d ha (LinearMap.ker_eq_bot.mpr C.injective) j hj
  rw [show u ∘ j = hF.compact from funext he] at e
  have ht := U.lemma_8_3 d ha C hα hβ
  have : Module.Finite (Poly W) (Theta (Poly V) (Poly W) (a ∘ j) hF.compact) := by
    unfold Theta
    rw [← e]
    exact ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := R.filtration α β hα hβ
  obtain ⟨ho,hl⟩ := R.lemma_8_4 α β hα hβ
  let E := Submodule.quotEquivOfEq _ _ e
  refine ⟨ht,h₁,h₂,h₃,h₄,(R.graded α β hα hβ).comp E.toLinearMap,ho.comp E.surjective,?_⟩
  intro l z
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,E,b.along_action j _ e,hl]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
