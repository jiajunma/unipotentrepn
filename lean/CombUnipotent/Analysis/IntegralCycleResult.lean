import CombUnipotent.Analysis.IntegralCycleAxes

/-! # The upper bound for the actual full lift on a multiplicity-free weak cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open Moment Module BMSZ.Orbit Symplectic Heisenberg _root_.ILS
open scoped Classical TensorProduct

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
  {m : ℕ} {xs : DualPart}
  {l : ℕ} (A : Oscillator (G × H) l)
  {j : L →* G} {P' : Paths W G D'}
  {E : InductionStep.Associated.{0} G}

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized

variable {G₁ H₁ : Type*} [Group G₁] [Group H₁]
  {P₀ : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G₁ Q} {t : PolarOrbit.Cover H₁ P₀}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G₁ → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H₁ a}
  {u : G₁ → F.Gr →+ F.Gr}
  {d : Polarized.Compatible s u}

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

open Moment.Cycle BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {γ : RootType} {μ : G₁ →* ℂ} {ν : H₁ →* ℂ} {o : Kind}
    (S : Indexed s (Cycle.source Q xs)) (J : Indexed (dualCover t) (orbitRanks P₀ xs))

variable
    (U₀ : PolynomialActions s t β a b) (Y₀ : Polarized P₀ Q xs α β)
    (hu : d.Algebraic) (k : K → G₁) (hk : Covers s k)
    (hF : Layers.Good P i r F) (he : ∀ h, u (k h) = hF.compact h)
    (hm : power F.Gr (input Q xs) m = ⊥)
    (τ : L → H₁)
    (B : Adapted (P₀.howeSpace Q Y₀.dual) l)
    (hA : Implements B σ η A)
    (hk' : PolynomialActions.CompactAgreement A s t σ η i j k τ)
    (hs : Fock.Schrodinger.Axes η P) (ht : Fock.Schrodinger.Axes σ P')
    (hc : ∀ x, Continuous fun k ↦ r (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) r {κ | Continuous κ})
    (hj : Continuous j) (hτ : Covers (dualCover t) τ)

include dl U₀ hu hk he hm hA hk' hs ht hc ha hj hτ

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta

theorem Upper.of_ordinary_lines
    (hg : P₀.d = ordinaryGrade (ordinary γ)) (hε : P₀.ε = P₀.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (v : Vacuum s t γ Q.gradingSignature P₀.gradingSignature μ ν)
    (hw : ∀ i : (Cycle.source Q xs).points,
      forget (((S.reduced (normal_source v)).associated hk).value hF.compact) i ≤ 1)
    (hd : ∀ n < m, LineData μ (ordinary γ) xs (d.layer (preserves d xs) n)
      (fun R ↦ Admissible R γ))
    (hfull : ∀ R : Layers W (Fock.Analytic.Lift A r),
      ∀ hR : Layers.Good P' j (full A r) R,
      ((J.reduced (normal_target v)).associated hτ).valid hR.compact →
        E.has (full A r) (((J.reduced (normal_target v)).associated hτ).value hR.compact)) :
    Upper E A r (MYD.formula (ordinary γ) xs Q.gradingSignature
      P₀.gradingSignature (((S.reduced (normal_source v)).associated hk).value hF.compact)) := by
  have := Polarized.graded_noetherian hF
  rw [show hF.compact = u ∘ k from funext fun x ↦ (he x).symm] at hw
  have hl := ordinary_lines S hk hu hm γ (normal_source v) hw hd
  exact Upper.of_orbit_formula (dl := dl) A S J U₀ Y₀ hu k hk hF he hm τ B hA hk'
    hs ht hc ha hj hτ (normal_source v) (normal_target v) hfull
    (ordinary_upper U₀ Y₀ S J hk hu hm hg hε hp v hl)

theorem Upper.of_star_lines
    (hr : Graded.Realizes P₀ o) (hq : quaternionic o)
    (hp : Partition (BMSZ.Orbit.orthogonal o) xs) (v : StarVacuum s t)
    (hw : ∀ i : (Cycle.source Q xs).points,
      forget (((S.reduced (star_normals v).1).associated hk).value hF.compact) i ≤ 1)
    (hd : ∀ n < m, LineData 1 o xs (d.layer (preserves d xs) n) LinearAdmissible)
    (hfull : ∀ R : Layers W (Fock.Analytic.Lift A r),
      ∀ hR : Layers.Good P' j (full A r) R,
      ((J.reduced (star_normals v).2).associated hτ).valid hR.compact →
        E.has (full A r) (((J.reduced (star_normals v).2).associated hτ).value hR.compact)) :
    Upper E A r (MYD.formula o xs Q.gradingSignature
      P₀.gradingSignature (((S.reduced (star_normals v).1).associated hk).value hF.compact)) := by
  have := Polarized.graded_noetherian hF
  rw [show hF.compact = u ∘ k from funext fun x ↦ (he x).symm] at hw
  have hl := star_lines S hk hu hm (star_normals v).1 hw hd
  exact Upper.of_orbit_formula (dl := dl) A S J U₀ Y₀ hu k hk hF he hm τ B hA hk'
    hs ht hc ha hj hτ (star_normals v).1 (star_normals v).2 hfull
    (star_upper U₀ Y₀ S J hk hu hm hr hq hp v hl)

end BMSZ.Analysis.SectionTen.InductionStep
