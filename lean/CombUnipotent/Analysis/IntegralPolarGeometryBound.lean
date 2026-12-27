import CombUnipotent.Analysis.IntegralTenReading
import CombUnipotent.Analysis.IntegralPolarBound

/-! # The one-step geometric bound via the explicit sum over the source layers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment

universe u
def Associated.via {S L H C : Type*} [CommRing S] [AddCommGroup C] [PartialOrder C]
    (Z : Associated.{u} S L C) (j : L → H) : Associated.{u} S H C where
  valid v := Z.valid (v ∘ j)
  value v := Z.value (v ∘ j)
  zero v := Z.zero (v ∘ j)
  positive hv := Z.positive hv
  short i q hi hq he hf hg hv :=
    Z.short i q hi hq he (fun l x ↦ hf (j l) x) (fun l x ↦ hg (j l) x) hv

end BMSZ.Analysis.SectionTen.Moment

namespace BMSZ.Analysis.SectionTen.InductionStep
open Moment Module BMSZ.Orbit Symplectic Heisenberg _root_.ILS
open scoped Classical TensorProduct

universe w
variable {K L D D' V W : Type*} {G H : Type}
  [Group K] [Group L] [Group H] [Group G] [Fintype D] [Fintype D']
  [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {X ι : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {F : Layers V X} {P : Paths V H D} {i : K →* H} {r : H →* (X →L[ℂ] X)}
  {C : Type*} [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {m : ℕ} {Z : Moment.Associated.{0} (Poly W) L C} {xs : DualPart}
  {l : ℕ} (A : Oscillator (G × H) l)
  {j : L →* G} {P' : Paths W G D'} {v : C →+ MarkedCycle}
  {E : InductionStep.Associated.{0} G}

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized

variable {G₁ H₁ J : Type*} [Group G₁] [Group H₁]
  {P₀ : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G₁ Q} {t : PolarOrbit.Cover H₁ P₀}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G₁ → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H₁ a}
  {D₀ : Fock.Joint F ι J K} {u : G₁ → F.Gr →+ F.Gr}
  {d : Polarized.Compatible s u} {T₀ : OrbitTable.{0,w} t xs C}

theorem Upper.of_polarized
    (U₀ : PolynomialActions s t β a b) (Y₀ : Polarized P₀ Q xs α β)
    (hu : d.Algebraic) (k : K → G₁) (hk : ∀ g ∈ Q.compactGroup, ∃ h, s.rep (k h) = g)
    (hF : Layers.Good P i r F) (he : ∀ h, u (k h) = hF.compact h)
    (D₁ : Fock.Representation hF D₀ (b.along k)) (hm : power F.Gr (input Q xs) m = ⊥)
    (τ : L → H₁) (e : T₀.Formula (Z.via τ))
    (R : Layers W (CompletedTensor X (Model l) ⧸ Positive.Target.rel (⇑r) (Symplectic.source A)))
    (hR : Layers.Good P' j (full A r) R)
    (q₀ : (D₁.layers α β Y₀.target_map).Gr →ₗ[Poly W] R.Gr) (hq : Function.Surjective q₀)
    (hq' : ∀ l x, q₀ (D₁.action α β Y₀.source_map Y₀.target_map (τ l) x) = hR.compact l (q₀ x))
    (hv : Monotone v) (hfull : Z.valid hR.compact → E.has (full A r) (v (Z.value hR.compact))) :
    Upper E A r (v (T₀.upper U₀ Y₀ d m)) := by
  obtain ⟨_,_,ht,hgeo⟩ := Polarized.theorem_8_17 U₀ d hu Y₀ k hk hF he D₁ hm e
  have ht' : Z.valid ((D₁.action α β Y₀.source_map Y₀.target_map) ∘ τ) := ht
  obtain ⟨hfull',hsm⟩ := Moment.Associated.of_surjection ht' q₀ hq hq'
  exact ⟨_,_,hfull hfull',hv hsm,hv hgeo⟩

end BMSZ.Analysis.SectionTen.InductionStep
