import CombUnipotent.Analysis.IntegralFockUpper
import CombUnipotent.Analysis.IntegralFockDenseTypes

/-! # The analytic lift has finite compact multiplicities before any cycle comparison -/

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

variable {G₁ H₁ J : Type*} [Group G₁] [Group H₁]
  {P₀ : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G₁ Q} {t : PolarOrbit.Cover H₁ P₀}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G₁ → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H₁ a}
  {D₀ : Fock.Joint F ι J K} {u : G₁ → F.Gr →+ F.Gr}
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
  {φ : Fock.Pol ι →ₗ[ℂ] Model l}

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient
open Fock.Analytic

include dl in
theorem multiplicity_of_fock
    (U₀ : PolynomialActions s t β a b) (Y₀ : Polarized P₀ Q xs α β)
    (hu : d.Algebraic) (k : K → G₁) (hk : ∀ g ∈ Q.compactGroup, ∃ h, s.rep (k h) = g)
    (hF : Layers.Good P i r F) (he : ∀ h, u (k h) = hF.compact h)
    (D₁ : Fock.Representation hF D₀ (b.along k)) (hm : power F.Gr (input Q xs) m = ⊥)
    (τ : L → H₁) (hτ : ∀ g ∈ P₀.compactGroup, ∃ l, t.rep (τ l) = g)
    (hφ : Fock.Analytic.Match A D₁ P' j τ φ)
    (hc : ∀ x, Continuous fun k ↦ r (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) r {κ | Continuous κ})
    (hj : Continuous j) : IrreducibleMultiplicity j (full A r) := by
  obtain ⟨hf,hp,hx,hs,_,f,hf',heq⟩ := U₀.lemma_8_4 d hu (PolynomialActions.chart Y₀)
    Y₀.source_map Y₀.target_map k hk hF he D₁
  have := theta_noetherian (a := a) (v := u) Y₀.target_map
  obtain ⟨m',hm'⟩ := Y₀.target_bound (a := a) (v := u) hm
  have hct := full_strong r A hj
  have hcpl : @CompleteSpace (CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A))
      (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (Positive.Target.rel r (Symplectic.source A)).toAddSubgroup
  have hclosed : IsClosed
      (Positive.Target.rel r (Symplectic.source A) : Set (CompletedTensor X (Model l))) :=
    StarExact.relations_closed _
  have rel := SourceMatch.relations A r φ hφ.src D₁.move
  have hdense := Fock.Analytic.dense A r φ rel hφ.dense (Fock.dense_alg hF hc ha)
  obtain ⟨U,C',hC⟩ := full_derivatives A r hφ.smooth
  let T := D₁.compactData (Fock.of_pullback α β Y₀.source_map)
  refine Covariants.multiplicity (dk := dl) (Y := CompletedTensor X (Model l) ⧸
    Positive.Target.rel r (Symplectic.source A)) (t := full A r) (i := j)
    (R := D₁.layers α β Y₀.target_map) (g := fun l ↦ T.t (τ l)) (u := b.action u)
    hcpl hct hτ hm' hp hx (fun l n ↦ hs n (τ l)) f hf'
    (U₀.target_compatible (c := Y₀) u).semi (fun l ↦ heq (τ l))
    rel.proj hdense ?_ C'.act ?_
  · intro a z
    refine rel.intertwines _ (D₁.central (Fock.of_pullback α β Y₀.source_map) (τ a))
      (full A r (j a)).toLinearMap ?_ z
    intro p x
    change Fock.Analytic.pure A r (φ ((b.along k).move (τ a) p)) x.val =
      full A r (j a) (Fock.Analytic.pure A r (φ p) x.val)
    rw [hφ.compact,target_eq]
  intro z x
  refine rel.intertwines _ (D₁.tgtCentral z) (C'.act z) ?_ x
  intro p y
  change Fock.Analytic.pure A r (φ ((D₁.tgtTail z).op (Fock.creation z) p)) y.val =
    C'.act z (Fock.Analytic.pure A r (φ p) y.val)
  rw [hφ.target_lie U,hC]

end BMSZ.Analysis.SectionTen.InductionStep
