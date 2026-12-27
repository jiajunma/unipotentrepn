import CombUnipotent.Analysis.IntegralCycleReflectionBound
import CombUnipotent.Analysis.IntegralFockMultiplicity
import CombUnipotent.Analysis.IntegralFockIntegral
import CombUnipotent.Analysis.IntegralFockAxesResult

/-! # Deriving both graded projections for the actual integral quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized Symplectic Heisenberg MeasureTheory QuotientDual
open scoped Classical

variable {V K L D D' G₁ Λ : Type*} {W G H H₁ : Type}
  [Group G] [Group H] [Group K] [Group L] [Group G₁] [Group H₁] [Fintype D] [Fintype D']
  [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace H] [MeasurableMul H]
  {dh : Measure H} [dh.IsMulRightInvariant]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G₁ Q} {t : PolarOrbit.Cover H₁ P}
  {xs : DualPart} {O : OrbitRanks W xs} (J : Indexed (dualCover t) O)
  {τ : L → H₁} (hτ : Covers (dualCover t) τ) {η : H₁ →* ℂ} (hη : Normal (dualCover t) η)
  {X ι : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [PolynormableSpace ℂ X] [T2Space X] [FirstCountableTopology X] [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G₁ → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H₁ a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (U : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
  {F : Layers V X} {p : Paths V H D} {p' : Paths W G D'} {i : K →* H} {j : L →* G}
  {r : H →* (X →L[ℂ] X)} {D₀ : Fock.Joint F ι Λ K} {v : G₁ → F.Gr →+ F.Gr}
  {d : Compatible s v} {m l : ℕ} (A : Oscillator (G × H) l)
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  {dl : Measure L} [IsFiniteMeasure dl]
  [dl.IsMulRightInvariant] [dl.IsOpenPosMeasure] [dl.IsInvInvariant]
  {φ : Fock.Pol ι →ₗ[ℂ] Model l}
  {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] {E : Pairing X Y}
  {P₁ : Seminorm ℂ (CompletedTensor X (Model l))} {P₂ : Seminorm ℂ (CompletedTensor Y (Model l))}
  {C : ℝ}

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

include dl in
/-- A single convergent pairing suffices. Both graded projections come from
the comparison with the analytic oscillator and the integral projection. -/
theorem integral (ha : d.Algebraic) (k : K → G₁) (hk : Covers s k)
    (hF : Layers.Good p i r F) (he : ∀ g, v (k g) = hF.compact g)
    (R : Fock.Representation hF D₀ (b.along k)) (hm : power F.Gr (input Q xs) m = ⊥)
    (hφ : Fock.Analytic.Match A R p' j τ φ)
    (hc : ∀ x, Continuous fun g ↦ r (i g)⁻¹ x)
    (hu : Accepts dk (fun g ↦ (i g)⁻¹) r {κ | Continuous κ}) (hj : Continuous j)
    (I : MatrixIntegral dh (coefficients r E) (fun h ↦ A.coeff (1,h)) P₁ P₂ C) :
    ∃ (S : Layers W (Fock.Analytic.Lift A r)) (hS : Layers.Good p' j (Symplectic.full A r) S)
      (T : Layers W (CompletedTensor X (Model l) ⧸ I.form.ker))
      (hT : Layers.Good p' j ((Symplectic.target A).onQuotient I) T),
    Valid (dualCover t) τ xs hT.compact ∧
    Comparison (classes J hτ hT.compact hS.compact ((R.action α β c.source_map c.target_map) ∘ τ)
      ((table J).upper U c d m))
      (((J.reduced hη).associated hτ).value hT.compact) ((J.table η).upper U c d m) := by
  have hd := InductionStep.multiplicity_of_fock (dl := dl) A U c ha k hk hF he R hm
    τ hτ hφ hc hu hj
  obtain ⟨_,_,_,_,hg,_⟩ := U.lemma_8_4 d ha (PolynomialActions.chart c)
    c.source_map c.target_map k hk hF he R
  obtain ⟨S,hS,q,hq,eq⟩ := hφ.graded (dl := dl) α β c.source_map c.target_map hj
    (Fock.dense_alg hF hc hu) hd hg
  obtain ⟨T,hT,f,hf,ef⟩ := Fock.Analytic.integral_graded (dl := dl) I hj hS
  exact ⟨S,hS,T,hT,graded J hτ hη U c ha k hk hF he R hm q hq eq f hf ef⟩

variable {σ : G →* P.realGroup} {δ : H →* Q.realGroup}
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T1Space G] [T1Space H]
  [Finite σ.ker] [Finite δ.ker]

include dl in
/-- The polynomial model and the comparison intertwiner can be obtained
from the implementing oscillator and matrix paths on the two groups. -/
theorem integral_axes (ha : d.Algebraic) (k : K → G₁) (hk : Covers s k)
    (hF : Layers.Good p i r F) (he : ∀ g, v (k g) = hF.compact g)
    (hm : power F.Gr (input Q xs) m = ⊥)
    (B : Adapted (P.howeSpace Q c.dual) l) (hA : Implements B σ δ A)
    (hK : PolynomialActions.CompactAgreement A s t σ δ i j k τ)
    (hs : Fock.Schrodinger.Axes δ p) (ht : Fock.Schrodinger.Axes σ p')
    (hc : ∀ x, Continuous fun g ↦ r (i g)⁻¹ x)
    (hu : Accepts dk (fun g ↦ (i g)⁻¹) r {κ | Continuous κ}) (hj : Continuous j)
    (I : MatrixIntegral dh (coefficients r E) (fun h ↦ A.coeff (1,h)) P₁ P₂ C) :
    ∃ (D₁ : Fock.Joint F ι (Coordinate V) K) (R : Fock.Representation hF D₁ (b.along k))
      (S : Layers W (Fock.Analytic.Lift A r)) (hS : Layers.Good p' j (Symplectic.full A r) S)
      (T : Layers W (CompletedTensor X (Model l) ⧸ I.form.ker))
      (hT : Layers.Good p' j ((Symplectic.target A).onQuotient I) T),
    Valid (dualCover t) τ xs hT.compact ∧
    Comparison (classes J hτ hT.compact hS.compact ((R.action α β c.source_map c.target_map) ∘ τ)
      ((table J).upper U c d m))
      (((J.reduced hη).associated hτ).value hT.compact) ((J.table η).upper U c d m) := by
  obtain ⟨M⟩ := Fock.Oscillator.exists_oscillator (PolynomialActions.chart c)
  obtain ⟨D₁,R,_,_,_,hφ⟩ := U.witness (PolynomialActions.chart c) c.onto
    c.source_map c.target_map hF B hA hK
    (Fock.Schrodinger.WeylAlong.source_axes M c.injective c.onto hA hs)
    (Fock.Schrodinger.WeylAlong.target_axes M c.injective c.onto hA ht)
  exact ⟨D₁,R,integral (dl := dl) J hτ hη U c A ha k hk hF he R hm hφ hc hu hj I⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
