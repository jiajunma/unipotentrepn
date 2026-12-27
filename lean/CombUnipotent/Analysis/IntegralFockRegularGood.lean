import CombUnipotent.Analysis.IntegralFockRegularAxes

/-! # The filtered full quotient before a cycle theory is chosen -/

noncomputable section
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

variable {G₁ H₁ : Type*} [Group G₁] [Group H₁]
  {P₀ : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G₁ Q} {t : PolarOrbit.Cover H₁ P₀}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G₁ → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H₁ a}
  {u : G₁ → F.Gr →+ F.Gr}
  {d : Polarized.Compatible s u} {T₀ : OrbitTable.{0,w} t xs C}

open MeasureTheory QuotientDual
variable [PolynormableSpace ℂ X] [T2Space X] [FirstCountableTopology X]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  {dl : Measure L} [IsFiniteMeasure dl]
  [dl.IsMulRightInvariant] [dl.IsOpenPosMeasure] [dl.IsInvInvariant]
  {σ : G →* P₀.realGroup} {η : H →* Q.realGroup}

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T1Space G] [T1Space H]
  [Finite σ.ker] [Finite η.ker]

include dl in
theorem good_of_axes
    (U₀ : PolynomialActions s t β a b) (Y₀ : Polarized P₀ Q xs α β)
    (hu : d.Algebraic) (k : K → G₁) (hk : ∀ g ∈ Q.compactGroup, ∃ h, s.rep (k h) = g)
    (hF : Layers.Good P i r F) (he : ∀ h, u (k h) = hF.compact h)
    (hm : power F.Gr (input Q xs) m = ⊥)
    (τ : L → H₁)
    (B : Adapted (P₀.howeSpace Q Y₀.dual) l)
    (hA : Implements B σ η A)
    (hk' : PolynomialActions.CompactAgreement A s t σ η i j k τ)
    (hs : Fock.Schrodinger.Axes η P) (ht : Fock.Schrodinger.Axes σ P')
    (hc : ∀ x, Continuous fun k ↦ r (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) r {κ | Continuous κ})
    (hj : Continuous j) (hτ : ∀ g ∈ P₀.compactGroup, ∃ l, t.rep (τ l) = g)
    : ∃ (R : Layers W (Fock.Analytic.Lift A r)) (hR : Layers.Good P' j (full A r) R)
        (p : Theta (Poly V) (Poly W) a u →ₗ[Poly W] R.Gr),
        Function.Surjective p ∧ (∀ l x, p (b.action u (τ l) x) = hR.compact l (p x)) ∧
        IsNoetherian (Poly W) R.Gr ∧ ∃ n, power R.Gr (output P₀ xs) n = ⊥ := by
  obtain ⟨R⟩ := Fock.Oscillator.exists_oscillator (PolynomialActions.chart Y₀)
  obtain ⟨_,M,_,_,_,hφ⟩ := U₀.witness (PolynomialActions.chart Y₀) Y₀.onto
    Y₀.source_map Y₀.target_map hF B hA hk'
    (Fock.Schrodinger.WeylAlong.source_axes R Y₀.injective Y₀.onto hA hs)
    (Fock.Schrodinger.WeylAlong.target_axes R Y₀.injective Y₀.onto hA ht)
  have hd := multiplicity_of_fock (dl := dl) A U₀ Y₀ hu k hk hF he M hm τ hτ hφ hc ha hj

  obtain ⟨htheta,_,_,_,hg,f,hf,hf'⟩ := U₀.lemma_8_4 d hu (PolynomialActions.chart Y₀)
    Y₀.source_map Y₀.target_map k hk hF he M
  obtain ⟨R',hR,q,hq,hq'⟩ := hφ.graded (dl := dl) α β Y₀.source_map Y₀.target_map
    hj (Fock.dense_alg hF hc ha) hd hg
  have := theta_noetherian (a := a) (v := u) Y₀.target_map
  obtain ⟨n,hn⟩ := Y₀.target_bound (a := a) (v := u) hm
  have hepi : Function.Surjective (q.comp f) := hq.comp hf
  refine ⟨R',hR,q.comp f,hepi,?_,isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hepi),
    n,Covariants.quotient_killed _ hepi hn⟩
  intro l x
  rw [LinearMap.comp_apply,hf',hq',LinearMap.comp_apply]

end BMSZ.Analysis.SectionTen.InductionStep
