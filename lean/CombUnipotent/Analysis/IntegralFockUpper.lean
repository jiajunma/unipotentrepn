import CombUnipotent.Analysis.IntegralFockMatch
import CombUnipotent.Analysis.IntegralPolarGeometryBound
import CombUnipotent.Analysis.IntegralFockClassical

/-! # The upper bound via the actual polynomial oscillator comparison -/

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

include dl in
theorem Upper.of_fock
    (U₀ : PolynomialActions s t β a b) (Y₀ : Polarized P₀ Q xs α β)
    (hu : d.Algebraic) (k : K → G₁) (hk : ∀ g ∈ Q.compactGroup, ∃ h, s.rep (k h) = g)
    (hF : Layers.Good P i r F) (he : ∀ h, u (k h) = hF.compact h)
    (D₁ : Fock.Representation hF D₀ (b.along k)) (hm : power F.Gr (input Q xs) m = ⊥)
    (τ : L → H₁) (e : T₀.Formula (Z.via τ))
    (hφ : Fock.Analytic.Match A D₁ P' j τ φ)
    (hc : ∀ x, Continuous fun k ↦ r (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) r {κ | Continuous κ})
    (hj : Continuous j) (hd : IrreducibleMultiplicity j (full A r))
    (hv : Monotone v)
    (hfull : ∀ R : Layers W (Fock.Analytic.Lift A r),
      ∀ hR : Layers.Good P' j (full A r) R,
      Z.valid hR.compact → E.has (full A r) (v (Z.value hR.compact))) :
    Upper E A r (v (T₀.upper U₀ Y₀ d m)) := by
  obtain ⟨_,_,_,_,hg,_⟩ := U₀.lemma_8_4 d hu (PolynomialActions.chart Y₀)
    Y₀.source_map Y₀.target_map k hk hF he D₁
  obtain ⟨R,hR,q,hq,hq'⟩ := hφ.graded (dl := dl) α β Y₀.source_map Y₀.target_map
    hj (Fock.dense_alg hF hc ha) hd hg
  exact Upper.of_polarized A U₀ Y₀ hu k hk hF he D₁ hm τ e R hR q hq hq' hv (hfull R hR)

end BMSZ.Analysis.SectionTen.InductionStep
