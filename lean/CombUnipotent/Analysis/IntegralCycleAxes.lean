import CombUnipotent.Analysis.IntegralCycleLineData
import CombUnipotent.Analysis.IntegralFockRegularAxes

/-! # Compact lifting to the combinatorial upper bound on the full smooth lift -/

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

include dl hu hk he hm hA hk' hs ht hc ha hj hτ

theorem Upper.of_orbit_formula (hn : Normal s μ) (hn' : Normal (dualCover t) ν)
    (hfull : ∀ R : Layers W (Fock.Analytic.Lift A r),
      ∀ hR : Layers.Good P' j (full A r) R,
      ((J.reduced hn').associated hτ).valid hR.compact →
        E.has (full A r) (((J.reduced hn').associated hτ).value hR.compact))
    (h : (J.table ν).upper U₀ Y₀ d m = MYD.formula o xs Q.gradingSignature
      P₀.gradingSignature (((S.reduced hn).associated hk).value (u ∘ k))) :
    Upper E A r (MYD.formula o xs Q.gradingSignature
      P₀.gradingSignature (((S.reduced hn).associated hk).value hF.compact)) := by
  have eq : hF.compact = u ∘ k := funext fun x ↦ (he x).symm
  rw [eq,← h]
  exact Upper.of_regular_axes (dl := dl) (v := AddMonoidHom.id MarkedCycle)
    A U₀ Y₀ hu k hk hF he hm τ (J.formula hn' hτ) B hA hk' hs ht hc ha hj hτ
    monotone_id hfull

end BMSZ.Analysis.SectionTen.InductionStep
